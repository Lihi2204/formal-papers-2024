module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Laura Mančinska,
   Manaswi Paraashar, "Quantum Advantage with Faulty Oracle", arXiv:2411.04931,
   https://arxiv.org/abs/2411.04931. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2411_04931.MultiBitOracle
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Correcting Arbitrary Quantum Query Algorithms and Main Theorem

This module formalizes Section 6 (`sec:any-algorithm`) and Section 2
(`thm: Informal Main Theorem`) of David Rasmussen Lolck, Laura Mančinska, and Manaswi Paraashar,
*Quantum Advantage with Faulty Oracle* (`arXiv:2411.04931`):

- Ideal `q`-query algorithm unitary `idealAlgUnitary` (`V`), robustified random unitary
  `robustAlgUnitary` (`V'`), and step-by-step faulty-oracle quantum channel `robustAlgChannel`
  (proved equal to the convex mixture over i.i.d. coin trajectories and realizable from
  `faultyOracleChannel f p` for any known `0 ≤ p ≤ 1 / 2` via noise padding with `2 q t` calls).
- Theorem 6.1 (`thm:bound-algorithm`, `prob_norm_robustAlg_sub_le`), proved by direct induction
  on `q` (corresponding to the hybrid order that keeps the scratchpad register in `|0^m⟩` before
  each replacement step).
- Corollary 6.2 (`main.tex:1016-1029`, `traceDistance_robustAlg_le`): trace-distance bound
  `T(V|φ⟩⟨φ|V*, tr_S V'(|φ⟩⟨φ| ⊗ |0^m⟩⟨0^m|)V'*) ≤ γ + δ`.
- Theorem 2.1 (`thm: Informal Main Theorem`, `main.tex:238-241`):
  - `robustify_queryAlgorithm_approx`: general POVM/relation problem simulation within arbitrary
    error slack `ε ∈ (0, 1]` using `O(q³ m² ln q)` faulty-oracle queries for any `p ≤ 1 / 2`.
  - `robustify_boundedError_function`: exact `4/5 → 4/5` bounded-error preservation for any
    function/decision problem via 3-way plurality vote using `O(q³ m² ln q)` queries.
- `main_theorems_nonvacuous`: concrete non-degenerate intended-domain witness (`n = 2, m = 2,
  q = 2, p = 1/3, T = Bool, Out = Bool`) simultaneously inhabiting all hypotheses.
-/

public section

namespace Papers.arxiv_2411_04931

open Cslib.Quantum Matrix
open scoped Kronecker ComplexOrder

/-! ### Ideal and robustified `q`-query algorithms -/

/-- Ideal `q`-query algorithm unitary `V = U_q (O_f ⊗ I_T) ⋯ U_1 (O_f ⊗ I_T)` acting on
`((Z × B) × T)` (`main.tex:990, 1018`). -/
def idealAlgUnitary {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    {q : ℕ} → (Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ) →
      unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ
  | 0, _ => 1
  | _ + 1, U =>
    U (Fin.last _) * liftLeftUnitary T (multiOracleUnitary f) *
      idealAlgUnitary f (fun i => U i.castSucc)

/-- Realization of the robustified algorithm unitary
`V'(ω) = (U_q ⊗ I_S)(G_f^t(ω_q) ⊗ I_T) ⋯ (U_1 ⊗ I_S)(G_f^t(ω_1) ⊗ I_T)`
acting on `(((Z × B) × T) × S)` (`main.tex:991, 1019`), where each oracle call `k : Fin q` uses
an independent pair `ω k = (c₁, c₂) ∈ {0, 1}^t × {0, 1}^t` (`2 q t` faulty-oracle calls total). -/
noncomputable def robustAlgUnitary {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) :
    {q : ℕ} →
      (Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ) →
      (Fin q → (Fin t → Bool) × (Fin t → Bool)) →
      unitaryGroup ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ
  | 0, _, _ => 1
  | _ + 1, U, ω =>
    liftLeftUnitary (Fin m → Bool) (U (Fin.last _)) *
      robustMultiFullOracleAuxUnitary f t (ω (Fin.last _)).1 (ω (Fin.last _)).2 *
      robustAlgUnitary f t (fun i => U i.castSucc) (fun i => ω i.castSucc)

private theorem liftLeftUnitary_mul_unitary {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U V : unitaryGroup ι ℂ) :
    liftLeftUnitary κ (U * V) = liftLeftUnitary κ U * liftLeftUnitary κ V := by
  apply Subtype.ext
  have hmul : ((liftLeftUnitary κ U * liftLeftUnitary κ V : unitaryGroup (ι × κ) ℂ) :
      Matrix (ι × κ) (ι × κ) ℂ) =
      (liftLeftUnitary κ U : Matrix (ι × κ) (ι × κ) ℂ) *
        (liftLeftUnitary κ V : Matrix (ι × κ) (ι × κ) ℂ) := rfl
  rw [coe_liftLeftUnitary, hmul, coe_liftLeftUnitary, coe_liftLeftUnitary, ← mul_kronecker_mul,
    Matrix.one_mul]
  rfl

private theorem liftLeftUnitary_one_unitary {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    liftLeftUnitary κ (1 : unitaryGroup ι ℂ) = 1 := by
  apply Subtype.ext
  rw [coe_liftLeftUnitary]
  change (1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) = 1
  rw [one_kronecker_one]

/-- Inductive deterministic error bound for Theorem 6.1: if every oracle call `k : Fin q` has
`ε`-accurate robust oracle coins (`GoodCoins t (ε / (2m))` on both halves), then
`‖((V ⊗ I_S) - V'(ω))(|φ⟩_{ZBT} ⊗ |0^m⟩_S)‖ ≤ q * ε`. -/
theorem norm_robustAlg_sub_le_of_good {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) {t : ℕ} (ht : 0 < t) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ {q : ℕ} (U : Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ)
      (ω : Fin q → (Fin t → Bool) × (Fin t → Bool)),
      (∀ k : Fin q, 0 < m →
        GoodCoins t (ε / (2 * (m : ℝ))) (ω k).1 ∧ GoodCoins t (ε / (2 * (m : ℝ))) (ω k).2) →
      ∀ φ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × T), ‖φ‖ ≤ 1 →
        ‖unitaryEquiv (liftLeftUnitary (Fin m → Bool) (idealAlgUnitary f U))
            (prodState φ (ket (zeroBits m))) -
          unitaryEquiv (robustAlgUnitary f t U ω)
            (prodState φ (ket (zeroBits m)))‖ ≤ (q : ℝ) * ε
  | 0, _, _, _, φ, _ => by
    simp only [idealAlgUnitary, robustAlgUnitary, liftLeftUnitary_one_unitary, sub_self,
      norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | q + 1, U, ω, hω, φ, hφ => by
    let Uinit : Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ :=
      fun i => U i.castSucc
    let ωinit : Fin q → (Fin t → Bool) × (Fin t → Bool) := fun i => ω i.castSucc
    let Ulast := liftLeftUnitary (Fin m → Bool) (U (Fin.last q))
    let Olast := liftLeftUnitary (Fin m → Bool) (liftLeftUnitary T (multiOracleUnitary f))
    let Glast := robustMultiFullOracleAuxUnitary (T := T) f t
      (ω (Fin.last q)).1 (ω (Fin.last q)).2
    let V := idealAlgUnitary f Uinit
    let V' := robustAlgUnitary f t Uinit ωinit
    let x := prodState φ (ket (zeroBits m))
    have hV_eq : liftLeftUnitary (Fin m → Bool) (idealAlgUnitary f U) =
        Ulast * Olast * liftLeftUnitary (Fin m → Bool) V := by
      simp only [idealAlgUnitary, liftLeftUnitary_mul_unitary, Ulast, Olast, V, Uinit]
    have hV'_eq : robustAlgUnitary f t U ω = Ulast * Glast * V' := rfl
    rw [hV_eq, hV'_eq]
    have h1 : ‖unitaryEquiv (Ulast * Olast * liftLeftUnitary (Fin m → Bool) V) x -
        unitaryEquiv (Ulast * Glast * liftLeftUnitary (Fin m → Bool) V) x‖ ≤ ε := by
      have hrew1 : Ulast * Olast * liftLeftUnitary (Fin m → Bool) V =
          Ulast * (Olast * liftLeftUnitary (Fin m → Bool) V) := mul_assoc _ _ _
      have hrew2 : Ulast * Glast * liftLeftUnitary (Fin m → Bool) V =
          Ulast * (Glast * liftLeftUnitary (Fin m → Bool) V) := mul_assoc _ _ _
      rw [hrew1, hrew2, unitaryEquiv_mul Ulast, unitaryEquiv_mul Ulast, ← map_sub,
        LinearIsometryEquiv.norm_map, unitaryEquiv_mul Olast, unitaryEquiv_mul Glast,
        unitaryEquiv_liftLeftUnitary_prodState, norm_sub_rev]
      have hVφ_norm : ‖unitaryEquiv V φ‖ ≤ 1 := by
        rw [LinearIsometryEquiv.norm_map]; exact hφ
      exact norm_robustMultiFullOracleAux_sub_le_of_good f ht hε
        (fun hm => (hω (Fin.last q) hm).1) (fun hm => (hω (Fin.last q) hm).2) hVφ_norm
    have h2 : ‖unitaryEquiv (Ulast * Glast * liftLeftUnitary (Fin m → Bool) V) x -
        unitaryEquiv (Ulast * Glast * V') x‖ ≤ (q : ℝ) * ε := by
      rw [unitaryEquiv_mul (Ulast * Glast), unitaryEquiv_mul (Ulast * Glast), ← map_sub,
        LinearIsometryEquiv.norm_map]
      exact norm_robustAlg_sub_le_of_good f ht hε Uinit ωinit
        (fun k hm => hω k.castSucc hm) φ hφ
    calc ‖unitaryEquiv (Ulast * Olast * liftLeftUnitary (Fin m → Bool) V) x -
            unitaryEquiv (Ulast * Glast * V') x‖
        = ‖(unitaryEquiv (Ulast * Olast * liftLeftUnitary (Fin m → Bool) V) x -
              unitaryEquiv (Ulast * Glast * liftLeftUnitary (Fin m → Bool) V) x) +
            (unitaryEquiv (Ulast * Glast * liftLeftUnitary (Fin m → Bool) V) x -
              unitaryEquiv (Ulast * Glast * V') x)‖ := by abel_nf
      _ ≤ ‖unitaryEquiv (Ulast * Olast * liftLeftUnitary (Fin m → Bool) V) x -
              unitaryEquiv (Ulast * Glast * liftLeftUnitary (Fin m → Bool) V) x‖ +
            ‖unitaryEquiv (Ulast * Glast * liftLeftUnitary (Fin m → Bool) V) x -
              unitaryEquiv (Ulast * Glast * V') x‖ := norm_add_le _ _
      _ ≤ ε + (q : ℝ) * ε := add_le_add h1 h2
      _ = ((q + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-- Good-event predicate for a `q`-query robust algorithm trajectory `ω`: every call `k : Fin q`
has `GoodCoins t (γ / (2 * q * m))` on both halves. -/
def GoodAlgTraj (q m t : ℕ) (γ : ℝ)
    (ω : Fin q → (Fin t → Bool) × (Fin t → Bool)) : Prop :=
  ∀ k : Fin q, 0 < m →
    GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) (ω k).1 ∧
    GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) (ω k).2

/-- Finite union bound on `PMF.toOuterMeasure`. -/
private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (μ : PMF α)
    (s : Finset ι) (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hsub := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) (E a) (⋃ i ∈ s, E i)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
         Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hsub
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htoReal
    linarith

/-- Probability lower bound on `GoodAlgTraj q m t γ` under
`t ≥ 6 π² q² m² ln(4 q δ⁻¹) / γ²` (for `q ≥ 1`, `γ > 0`, `0 < δ ≤ 1`). -/
theorem prob_goodAlgTraj {q m t : ℕ} {γ δ : ℝ} (hq : 0 < q) (hγ : 0 < γ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : 6 * Real.pi ^ 2 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 *
      Real.log (4 * (q : ℝ) * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype
        (Fin q → (Fin t → Bool) × (Fin t → Bool))).toOuterMeasure
      {ω | GoodAlgTraj q m t γ ω}).toReal := by
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin q → (Fin t → Bool) × (Fin t → Bool))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : {ω : Fin q → (Fin t → Bool) × (Fin t → Bool) | GoodAlgTraj q 0 t γ ω} =
        Set.univ := Set.eq_univ_of_forall fun _ _ h => absurd h (Nat.lt_irrefl 0)
    have huniv1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
      have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Set.univ
      simpa using h
    rw [huniv, huniv1]
    linarith
  · have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hγ' : 0 < γ / (2 * (q : ℝ) * (m : ℝ)) := by positivity
    have hδ'_pos : 0 < δ / (2 * (q : ℝ)) := by positivity
    have hδ'_le : δ / (2 * (q : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have ht_single : (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * (δ / (2 * (q : ℝ)))⁻¹) /
        (γ / (2 * (q : ℝ) * (m : ℝ))) ^ 2 ≤ (t : ℝ) := by
      refine le_trans (le_of_eq ?_) ht_bound
      have hlog_arg : 2 * (δ / (2 * (q : ℝ)))⁻¹ = 4 * (q : ℝ) * δ⁻¹ := by
        field_simp; ring
      rw [hlog_arg]
      field_simp
      ring
    have hgood_single := prob_goodCoins hγ' hδ'_pos hδ'_le ht_single
    -- Bound each bad half `B1 k` and `B2 k` by `δ / (2q)` via marginal projection.
    let B1 : Fin q → Set (Fin q → (Fin t → Bool) × (Fin t → Bool)) :=
      fun k => {ω | ¬ GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) (ω k).1}
    let B2 : Fin q → Set (Fin q → (Fin t → Bool) × (Fin t → Bool)) :=
      fun k => {ω | ¬ GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) (ω k).2}
    have hB1 : ∀ k : Fin q, (μ.toOuterMeasure (B1 k)).toReal ≤ δ / (2 * (q : ℝ)) := by
      intro k
      have hmap : μ.map (fun ω => (ω k).1) =
          Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool) := by
        have h1 : μ.map (fun ω => ω k) =
            Cslib.Probability.PMF.uniformOfFintype ((Fin t → Bool) × (Fin t → Bool)) := by
          dsimp only [μ]
          rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
        have h2 : (fun ω : Fin q → (Fin t → Bool) × (Fin t → Bool) => (ω k).1) =
            Prod.fst ∘ (fun ω => ω k) := rfl
        rw [h2, ← PMF.map_comp, h1, Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]
      have hev : μ.toOuterMeasure (B1 k) =
          (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
            {c | GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) c}ᶜ := by
        rw [← hmap, PMF.toOuterMeasure_map_apply]
        rfl
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool))
        {c | GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) c}
      rw [hev]
      linarith
    have hB2 : ∀ k : Fin q, (μ.toOuterMeasure (B2 k)).toReal ≤ δ / (2 * (q : ℝ)) := by
      intro k
      have hmap : μ.map (fun ω => (ω k).2) =
          Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool) := by
        have h1 : μ.map (fun ω => ω k) =
            Cslib.Probability.PMF.uniformOfFintype ((Fin t → Bool) × (Fin t → Bool)) := by
          dsimp only [μ]
          rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
        have h2 : (fun ω : Fin q → (Fin t → Bool) × (Fin t → Bool) => (ω k).2) =
            Prod.snd ∘ (fun ω => ω k) := rfl
        rw [h2, ← PMF.map_comp, h1, Cslib.Probability.PMF.uniformOfFintype_prod_map_snd]
      have hev : μ.toOuterMeasure (B2 k) =
          (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
            {c | GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) c}ᶜ := by
        rw [← hmap, PMF.toOuterMeasure_map_apply]
        rfl
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool))
        {c | GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) c}
      rw [hev]
      linarith
    have hcompl_good := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {ω | GoodAlgTraj q m t γ ω}
    have hsub_compl : {ω | GoodAlgTraj q m t γ ω}ᶜ ⊆
        (⋃ k ∈ (Finset.univ : Finset (Fin q)), B1 k) ∪
          (⋃ k ∈ (Finset.univ : Finset (Fin q)), B2 k) := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, GoodAlgTraj] at hω
      push Not at hω
      obtain ⟨k, _, hbad⟩ := hω
      by_cases h1 : GoodCoins t (γ / (2 * (q : ℝ) * (m : ℝ))) (ω k).1
      · exact Or.inr (Set.mem_biUnion (Finset.mem_univ k) (hbad h1))
      · exact Or.inl (Set.mem_biUnion (Finset.mem_univ k) h1)
    have hbad_le : (μ.toOuterMeasure {ω | GoodAlgTraj q m t γ ω}ᶜ).toReal ≤ δ := by
      have hmono : (μ.toOuterMeasure {ω | GoodAlgTraj q m t γ ω}ᶜ).toReal ≤
          (μ.toOuterMeasure ((⋃ k ∈ (Finset.univ : Finset (Fin q)), B1 k) ∪
            (⋃ k ∈ (Finset.univ : Finset (Fin q)), B2 k))).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub_compl)
      have hunion := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr
          ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
           Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
        (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure)
          (⋃ k ∈ (Finset.univ : Finset (Fin q)), B1 k)
          (⋃ k ∈ (Finset.univ : Finset (Fin q)), B2 k))
      rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hunion
      have hb1 := (toOuterMeasure_biUnion_toReal_le μ Finset.univ B1).trans
        (Finset.sum_le_sum fun k _ => hB1 k)
      have hb2 := (toOuterMeasure_biUnion_toReal_le μ Finset.univ B2).trans
        (Finset.sum_le_sum fun k _ => hB2 k)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb1 hb2
      have hsum : (q : ℝ) * (δ / (2 * (q : ℝ))) + (q : ℝ) * (δ / (2 * (q : ℝ))) = δ := by
        field_simp; ring
      linarith
    linarith

/-- **Theorem 6.1 (`thm:bound-algorithm`, `main.tex:988-1008`)**:
Let `t ≥ 6 π² q² m² ln(4 q δ⁻¹) / γ²` (`q ≥ 1`, `γ > 0`, `0 < δ ≤ 1`). Over independent uniform
coin trajectories `ω : Fin q → (Fin t → Bool) × (Fin t → Bool)` (making `2 q t` calls to
`O_{f, 1/2}`), with probability at least `1 - δ`, simultaneously for every state
`|φ⟩_{ZBT}` (`‖φ‖ ≤ 1`), `‖((V ⊗ I_S) - V'(ω)) (|φ⟩_{ZBT} ⊗ |0^m⟩_S)‖ ≤ γ`. -/
theorem prob_norm_robustAlg_sub_le {n m q : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool))
    (U : Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ)
    {t : ℕ} {γ δ : ℝ} (hq : 0 < q) (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : 6 * Real.pi ^ 2 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 *
      Real.log (4 * (q : ℝ) * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype
        (Fin q → (Fin t → Bool) × (Fin t → Bool))).toOuterMeasure
      {ω | ∀ φ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × T), ‖φ‖ ≤ 1 →
        ‖unitaryEquiv (liftLeftUnitary (Fin m → Bool) (idealAlgUnitary f U))
            (prodState φ (ket (zeroBits m))) -
          unitaryEquiv (robustAlgUnitary f t U ω)
            (prodState φ (ket (zeroBits m)))‖ ≤ γ}).toReal := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- When `m = 0`, every robust oracle equals the ideal oracle, so error is `0 ≤ γ`.
    have hall : ∀ ω (φ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin 0 → Bool)) × T)), ‖φ‖ ≤ 1 →
        ‖unitaryEquiv (liftLeftUnitary (Fin 0 → Bool) (idealAlgUnitary f U))
            (prodState φ (ket (zeroBits 0))) -
          unitaryEquiv (robustAlgUnitary f t U ω)
            (prodState φ (ket (zeroBits 0)))‖ ≤ γ := by
      intro ω φ _
      have heq_u : ∀ (c₁ c₂ : Fin t → Bool),
          robustMultiFullOracleAuxUnitary (T := T) f t c₁ c₂ =
            liftLeftUnitary (Fin 0 → Bool) (liftLeftUnitary T (multiOracleUnitary f)) := by
        intro c₁ c₂
        apply Subtype.ext
        ext ⟨⟨⟨z₁, b₁⟩, w₁⟩, s₁⟩ ⟨⟨⟨z₂, b₂⟩, w₂⟩, s₂⟩
        have hb : b₁ = b₂ := funext fun i => Fin.elim0 i
        have hs : s₁ = s₂ := funext fun i => Fin.elim0 i
        subst hb; subst hs
        rw [robustMultiFullOracleAuxUnitary_apply, robustMultiFullOracleUnitary_entry,
          coe_tensorPairsUnitary, tensorPairsMatrix_apply, Finset.univ_eq_empty, Finset.prod_empty,
          coe_liftLeftUnitary, Matrix.kroneckerMap_apply, coe_liftLeftUnitary,
          Matrix.kroneckerMap_apply, multiOracleUnitary_apply, Matrix.one_apply, Matrix.one_apply]
        have hxor : bitXor b₁ (f z₂) = b₁ := funext fun i => Fin.elim0 i
        rw [hxor]
        by_cases hw : w₁ = w₂ <;> by_cases hz : z₁ = z₂ <;> simp [hw, hz]
      have hVeq : ∀ {k : ℕ}
          (Uk : Fin k → unitaryGroup (((Fin n → Bool) × (Fin 0 → Bool)) × T) ℂ)
          (ωk : Fin k → (Fin t → Bool) × (Fin t → Bool)),
          robustAlgUnitary f t Uk ωk =
            liftLeftUnitary (Fin 0 → Bool) (idealAlgUnitary f Uk) := by
        intro k
        induction k with
        | zero => intro _ _; simp [robustAlgUnitary, idealAlgUnitary, liftLeftUnitary_one_unitary]
        | succ k ih =>
          intro Uk ωk
          simp only [robustAlgUnitary, idealAlgUnitary, liftLeftUnitary_mul_unitary,
            heq_u, ih]
      rw [hVeq U ω, sub_self, norm_zero]
      exact le_of_lt hγ
    have huniv : {ω : Fin q → (Fin t → Bool) × (Fin t → Bool) |
        ∀ φ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin 0 → Bool)) × T), ‖φ‖ ≤ 1 →
          ‖unitaryEquiv (liftLeftUnitary (Fin 0 → Bool) (idealAlgUnitary f U))
              (prodState φ (ket (zeroBits 0))) -
            unitaryEquiv (robustAlgUnitary f t U ω)
              (prodState φ (ket (zeroBits 0)))‖ ≤ γ} = Set.univ :=
      Set.eq_univ_of_forall hall
    have huniv1 : ((Cslib.Probability.PMF.uniformOfFintype
        (Fin q → (Fin t → Bool) × (Fin t → Bool))).toOuterMeasure Set.univ).toReal = 1 := by simp
    rw [huniv, huniv1]
    linarith
  · have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlog_pos : 0 < Real.log (4 * (q : ℝ) * δ⁻¹) := by
      apply Real.log_pos
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
      nlinarith
    have ht : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht_bound)
    refine (prob_goodAlgTraj hq hγ hδ0 hδ1 ht_bound).trans ?_
    apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    apply MeasureTheory.OuterMeasure.mono
    intro ω hω φ hφ
    have hε0 : 0 ≤ γ / (q : ℝ) := by positivity
    have hdiv : (γ / (q : ℝ)) / (2 * (m : ℝ)) = γ / (2 * (q : ℝ) * (m : ℝ)) := by ring
    have hb := norm_robustAlg_sub_le_of_good f ht hε0 U ω
      (fun k hm' => hdiv.symm ▸ hω k hm') φ hφ
    have hcancel : (q : ℝ) * (γ / (q : ℝ)) = γ := mul_div_cancel₀ γ (ne_of_gt hqR)
    rwa [hcancel] at hb

/-! ### Step-by-step faulty-oracle channel and Corollary 6.2 (`main.tex:1016-1029`) -/

/-- Step-by-step `r`-query channel interleaving `faultyOracleChannel f (1 / 2)` with
`I_Z ⊗ ⊗_{i=1}^m R_θ` (`alg:robust-0-oracle-multi`, `main.tex:931-933`). -/
noncomputable def multiCoinsChannel {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (θ : ℝ) :
    ℕ →
      Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ →ₗ[ℂ]
        Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ
  | 0 => LinearMap.id
  | r + 1 =>
    (densityConj (liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m θ) :
      Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ)).comp
      ((faultyOracleChannel f (1 / 2)).comp (multiCoinsChannel f θ r))

/-- Exact equivalence between `r` sequential calls to the physical faulty-oracle channel
`O_{f, 1/2}` (interleaved with `I_Z ⊗ ⊗_i R_θ`) and the uniform mixture over `c ∈ {0, 1}^r`. -/
theorem multiCoinsChannel_eq_avg {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (θ : ℝ) :
    ∀ (r : ℕ) (ρ : Matrix ((Fin n → Bool) × (Fin m → Bool))
        ((Fin n → Bool) × (Fin m → Bool)) ℂ),
      multiCoinsChannel f θ r ρ =
        ∑ c : Fin r → Bool,
          (((Cslib.Probability.PMF.uniformOfFintype (Fin r → Bool) c).toReal : ℝ) : ℂ) •
            densityConj (multiCoinsUnitaryWithAngle f θ c :
              Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ) ρ
  | 0, ρ => by
    simp only [multiCoinsChannel, LinearMap.id_apply]
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, multiCoinsUnitaryWithAngle_zero,
      densityConj_one]
  | r + 1, ρ => by
    let ZM := (Fin n → Bool) × (Fin m → Bool)
    simp only [multiCoinsChannel, LinearMap.comp_apply]
    rw [multiCoinsChannel_eq_avg f θ r ρ]
    have hfault : ∀ σ : Matrix ZM ZM ℂ,
        faultyOracleChannel f (1 / 2) σ =
          ∑ b : Bool,
            (((Cslib.Probability.PMF.uniformOfFintype Bool b).toReal : ℝ) : ℂ) •
              densityConj (faultyMultiOracleUnitary f b : Matrix ZM ZM ℂ) σ := by
      intro σ
      rw [Fintype.sum_bool, faultyOracleChannel_apply]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, faultyMultiOracleUnitary_true,
        faultyMultiOracleUnitary_false]
      have hhalf : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
      have hhalf2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      have hone : densityConj ((1 : unitaryGroup ZM ℂ) : Matrix ZM ZM ℂ) σ = σ := by
        change densityConj (1 : Matrix ZM ZM ℂ) σ = σ
        exact densityConj_one σ
      rw [hhalf, hhalf2, hone]
    rw [hfault, map_sum]
    let eSnoc : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
      { toFun := fun c => (fun i => c i.castSucc, c (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun c => by
          funext i
          refine Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun ⟨ci, bl⟩ => by
          refine Prod.ext (funext fun i => by simp) (by simp) }
    have hcard : (Fintype.card (Fin (r + 1) → Bool) : ℝ) =
        (Fintype.card Bool : ℝ) * (Fintype.card (Fin r → Bool) : ℝ) := by
      have hc := Fintype.card_congr eSnoc
      rw [Fintype.card_prod] at hc
      rw [hc]
      push_cast
      ring
    have hprob : ∀ (b : Bool) (ci : Fin r → Bool),
        ((Cslib.Probability.PMF.uniformOfFintype Bool b).toReal : ℂ) *
          ((Cslib.Probability.PMF.uniformOfFintype (Fin r → Bool) ci).toReal : ℂ) =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (r + 1) → Bool)
          (eSnoc.symm (ci, b))).toReal : ℂ) := by
      intro b ci
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      norm_cast
      rw [hcard, mul_inv]
    have hRHS : ∑ c : Fin (r + 1) → Bool,
        (((Cslib.Probability.PMF.uniformOfFintype (Fin (r + 1) → Bool) c).toReal : ℝ) : ℂ) •
          densityConj (multiCoinsUnitaryWithAngle f θ c : Matrix ZM ZM ℂ) ρ =
        ∑ b : Bool, ∑ ci : Fin r → Bool,
          (((Cslib.Probability.PMF.uniformOfFintype (Fin (r + 1) → Bool)
            (eSnoc.symm (ci, b))).toReal : ℝ) : ℂ) •
            densityConj (multiCoinsUnitaryWithAngle f θ (eSnoc.symm (ci, b)) :
              Matrix ZM ZM ℂ) ρ := by
      have h1 : ∑ c : Fin (r + 1) → Bool,
          (((Cslib.Probability.PMF.uniformOfFintype (Fin (r + 1) → Bool) c).toReal : ℝ) : ℂ) •
            densityConj (multiCoinsUnitaryWithAngle f θ c : Matrix ZM ZM ℂ) ρ =
          ∑ x : (Fin r → Bool) × Bool,
            (((Cslib.Probability.PMF.uniformOfFintype (Fin (r + 1) → Bool)
              (eSnoc.symm x)).toReal : ℝ) : ℂ) •
              densityConj (multiCoinsUnitaryWithAngle f θ (eSnoc.symm x) : Matrix ZM ZM ℂ) ρ :=
        Fintype.sum_equiv eSnoc _ _ fun c => by simp
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hRHS]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ci _ => ?_
    rw [smul_smul, hprob b ci]
    congr 1
    rw [← densityConj_mul, ← densityConj_mul]
    congr 2
    change ((liftRightGeneralUnitary (Fin n → Bool) (multiRotUnitary m θ) : Matrix ZM ZM ℂ) *
        (faultyMultiOracleUnitary f b : Matrix ZM ZM ℂ) *
        (multiCoinsUnitaryWithAngle f θ ci : Matrix ZM ZM ℂ)) =
      (multiCoinsUnitaryWithAngle f θ (Fin.snoc ci b) : Matrix ZM ZM ℂ)
    rw [multiCoinsUnitaryWithAngle_succ]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rfl

/-- Step-by-step physical quantum channel of `F_f^t` (`alg:robust-0-oracle-multi`) making `t`
sequential calls to `faultyOracleChannel f (1 / 2)`. -/
noncomputable def robustMultiZeroOracleChannel {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) :
    Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ →ₗ[ℂ]
      Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ :=
  let R := densityConj (liftRightGeneralUnitary (Fin n → Bool)
    (multiRotUnitary m (-(Real.pi / 4))) :
      Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ)
  R.comp ((multiCoinsChannel f (Real.pi / (2 * (t : ℝ))) t).comp R)

/-- Exact equivalence between the physical `t`-call channel `robustMultiZeroOracleChannel f t`
and the uniform mixture over `c ∈ {0, 1}^t` of
`densityConj (robustMultiZeroOracleUnitary f t c)`. -/
theorem robustMultiZeroOracleChannel_eq_avg {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ)
    (ρ : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ) :
    robustMultiZeroOracleChannel f t ρ =
      ∑ c : Fin t → Bool,
        (((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool) c).toReal : ℝ) : ℂ) •
          densityConj (robustMultiZeroOracleUnitary f t c :
            Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ) ρ := by
  let ZM := (Fin n → Bool) × (Fin m → Bool)
  simp only [robustMultiZeroOracleChannel, LinearMap.comp_apply]
  rw [multiCoinsChannel_eq_avg, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul]
  congr 1
  rw [← densityConj_mul, ← densityConj_mul]
  congr 2
  rw [robustMultiZeroOracleUnitary_eq]
  rfl

/-- Single robust oracle channel `G_f^t ⊗ I_T` on density matrices on `(((Z × B) × T) × S)`,
defined as the uniform mixture over `(c₁, c₂) ∈ {0, 1}^t × {0, 1}^t` (equivalently `2t` calls to
`O_{f, 1/2}`, or to noise-padded `O_{f, p}` for any `0 ≤ p ≤ 1/2`). -/
noncomputable def robustMultiFullOracleAuxChannel {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) :
    Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
      ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ →ₗ[ℂ]
    Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
      ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ :=
  ∑ p : (Fin t → Bool) × (Fin t → Bool),
    (((Cslib.Probability.PMF.uniformOfFintype
      ((Fin t → Bool) × (Fin t → Bool)) p).toReal : ℝ) : ℂ) •
      densityConj (robustMultiFullOracleAuxUnitary (T := T) f t p.1 p.2 : Matrix _ _ ℂ)

/-- Step-by-step quantum channel of the robustified `q`-query algorithm `V'`, interleaving
`robustMultiFullOracleAuxChannel f t` with the algorithm unitaries `U_k ⊗ I_S`
(`main.tex:1016-1022`). -/
noncomputable def robustAlgChannel {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) :
    {q : ℕ} → (Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ) →
      Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
        ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ →ₗ[ℂ]
      Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
        ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ
  | 0, _ => LinearMap.id
  | _ + 1, U =>
    (densityConj (liftLeftUnitary (Fin m → Bool) (U (Fin.last _)) : Matrix _ _ ℂ)).comp
      ((robustMultiFullOracleAuxChannel f t).comp
        (robustAlgChannel f t (fun i => U i.castSucc)))

/-- Exact equivalence between the step-by-step quantum channel `robustAlgChannel` and the convex
mixture over full coin trajectories `ω : Fin q → (Fin t → Bool) × (Fin t → Bool)`. -/
theorem robustAlgChannel_eq_avg {n m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) :
    ∀ {q : ℕ} (U : Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ)
      (ρ : Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
        ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ),
      robustAlgChannel f t U ρ =
        ∑ ω : Fin q → (Fin t → Bool) × (Fin t → Bool),
          (((Cslib.Probability.PMF.uniformOfFintype
            (Fin q → (Fin t → Bool) × (Fin t → Bool)) ω).toReal : ℝ) : ℂ) •
            densityConj (robustAlgUnitary f t U ω : Matrix _ _ ℂ) ρ
  | 0, _, ρ => by
    simp only [robustAlgChannel, LinearMap.id_apply]
    have huniq : ∀ ω : Fin 0 → (Fin t → Bool) × (Fin t → Bool), ω = Fin.elim0 := fun ω =>
      funext fun i => Fin.elim0 i
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, robustAlgUnitary, densityConj_one]
  | q + 1, U, ρ => by
    let α := (Fin t → Bool) × (Fin t → Bool)
    let ZBTS := (((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)
    let Uinit := fun i : Fin q => U i.castSucc
    simp only [robustAlgChannel, LinearMap.comp_apply]
    rw [robustAlgChannel_eq_avg f t Uinit ρ]
    rw [robustMultiFullOracleAuxChannel, LinearMap.sum_apply, map_sum]
    -- Split the sum over `ω : Fin (q + 1) → α` into `ωinit : Fin q → α` and `plast : α`.
    let eSnoc : (Fin (q + 1) → α) ≃ (Fin q → α) × α :=
      { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last q))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ω => by
          funext i
          refine Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun ⟨ωi, pl⟩ => by
          refine Prod.ext (funext fun i => by simp) (by simp) }
    have hcard : (Fintype.card (Fin (q + 1) → α) : ℝ) =
        (Fintype.card α : ℝ) * (Fintype.card (Fin q → α) : ℝ) := by
      have hc := Fintype.card_congr eSnoc
      rw [Fintype.card_prod] at hc
      rw [hc]
      push_cast
      ring
    have hprob : ∀ (p : α) (ωi : Fin q → α),
        ((Cslib.Probability.PMF.uniformOfFintype α p).toReal : ℂ) *
          ((Cslib.Probability.PMF.uniformOfFintype (Fin q → α) ωi).toReal : ℂ) =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (q + 1) → α)
          (eSnoc.symm (ωi, p))).toReal : ℂ) := by
      intro p ωi
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      norm_cast
      rw [hcard, mul_inv]
    have hRHS : ∑ ω : Fin (q + 1) → α,
        (((Cslib.Probability.PMF.uniformOfFintype (Fin (q + 1) → α) ω).toReal : ℝ) : ℂ) •
          densityConj (robustAlgUnitary f t U ω : Matrix ZBTS ZBTS ℂ) ρ =
        ∑ p : α, ∑ ωi : Fin q → α,
          (((Cslib.Probability.PMF.uniformOfFintype (Fin (q + 1) → α)
            (eSnoc.symm (ωi, p))).toReal : ℝ) : ℂ) •
            densityConj (robustAlgUnitary f t U (eSnoc.symm (ωi, p)) : Matrix ZBTS ZBTS ℂ) ρ := by
      have h1 : ∑ ω : Fin (q + 1) → α,
          (((Cslib.Probability.PMF.uniformOfFintype (Fin (q + 1) → α) ω).toReal : ℝ) : ℂ) •
            densityConj (robustAlgUnitary f t U ω : Matrix ZBTS ZBTS ℂ) ρ =
          ∑ x : (Fin q → α) × α,
            (((Cslib.Probability.PMF.uniformOfFintype (Fin (q + 1) → α)
              (eSnoc.symm x)).toReal : ℝ) : ℂ) •
              densityConj (robustAlgUnitary f t U (eSnoc.symm x) : Matrix ZBTS ZBTS ℂ) ρ :=
        Fintype.sum_equiv eSnoc _ _ fun ω => by simp
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hRHS]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [LinearMap.smul_apply, map_smul, map_sum]
    refine Finset.sum_congr rfl fun ωi _ => ?_
    rw [smul_smul, mul_comm, hprob p ωi]
    congr 1
    rw [← densityConj_mul, ← densityConj_mul]
    congr 2
    change ((liftLeftUnitary (Fin m → Bool) (U (Fin.last q)) : Matrix ZBTS ZBTS ℂ) *
        (robustMultiFullOracleAuxUnitary (T := T) f t p.1 p.2 : Matrix ZBTS ZBTS ℂ) *
        (robustAlgUnitary f t Uinit ωi : Matrix ZBTS ZBTS ℂ)) =
      (robustAlgUnitary f t U (Fin.snoc ωi p) : Matrix ZBTS ZBTS ℂ)
    simp only [robustAlgUnitary, Fin.snoc_last, Fin.snoc_castSucc, Uinit]
    rfl

/-- `robustAlgChannel` preserves density matrices. -/
theorem isDensityMatrix_robustAlgChannel {n m q : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ)
    (U : Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ)
    {ρ : Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
      ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (robustAlgChannel f t U ρ) := by
  let ZBTS := (((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)
  rw [robustAlgChannel_eq_avg]
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin q → (Fin t → Bool) × (Fin t → Bool))
  have hterm : ∀ ω,
      IsDensityMatrix (densityConj (robustAlgUnitary f t U ω : Matrix ZBTS ZBTS ℂ) ρ) :=
    fun ω => hρ.densityConj (Matrix.mem_unitaryGroup_iff'.mp (robustAlgUnitary f t U ω).2)
  refine ⟨?_, ?_⟩
  · refine Matrix.posSemidef_sum Finset.univ fun ω _ => ?_
    have hnn : (0 : ℂ) ≤ (((μ ω).toReal : ℝ) : ℂ) := by
      rw [Complex.le_def]
      exact ⟨ENNReal.toReal_nonneg, rfl⟩
    exact (hterm ω).posSemidef.smul hnn
  · rw [Matrix.trace_sum]
    have hsum1 : ∑ ω, (μ ω).toReal = 1 := by
      simp [μ, Cslib.Probability.PMF.uniformOfFintype_apply]
    calc ∑ ω, ((((μ ω).toReal : ℝ) : ℂ) •
          densityConj (robustAlgUnitary f t U ω : Matrix ZBTS ZBTS ℂ) ρ).trace
        = ∑ ω, (((μ ω).toReal : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun ω _ => by
            rw [Matrix.trace_smul, (hterm ω).trace_eq_one, smul_eq_mul, mul_one]
      _ = ((∑ ω, (μ ω).toReal : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hsum1, Complex.ofReal_one]

/-- Helper: `partialTraceRight` of a pure product state `|ψ⟩ ⊗ |φ⟩` with `‖φ‖ = 1` is `|ψ⟩⟨ψ|`. -/
private theorem partialTraceRight_pureState_prodState {ι κ : Type*} [Fintype κ]
    (ψ : EuclideanSpace ℂ ι) {φ : EuclideanSpace ℂ κ} (hφ : ‖φ‖ = 1) :
    partialTraceRight (pureState (prodState ψ φ)) = pureState ψ := by
  have hkron : pureState (prodState ψ φ) = pureState ψ ⊗ₖ pureState φ := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [pureState_apply, prodState_apply, Matrix.kroneckerMap_apply, star_mul']
    ring
  rw [hkron, partialTraceRight_kronecker, trace_pureState, hφ, one_pow, Complex.ofReal_one,
    one_smul]

/-- **Corollary 6.2 (`main.tex:1016-1029`)**:
Let `t ≥ 6 π² q² m² ln(4 q δ⁻¹) / γ²` (`q ≥ 1`, `γ > 0`, `0 < δ ≤ 1`). Then for any normalized
input state `|φ⟩_{ZBT}` (`‖φ‖ = 1`),
`T(V|φ⟩⟨φ|V*, tr_S V'(|φ⟩⟨φ| ⊗ |0^m⟩⟨0^m|)V'*) ≤ γ + δ`. -/
theorem traceDistance_robustAlg_le {n m q : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (f : (Fin n → Bool) → (Fin m → Bool))
    (U : Fin q → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ)
    {t : ℕ} {γ δ : ℝ} (hq : 0 < q) (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : 6 * Real.pi ^ 2 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 *
      Real.log (4 * (q : ℝ) * δ⁻¹) / γ ^ 2 ≤ (t : ℝ))
    {φ : EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × T)} (hφ : ‖φ‖ = 1) :
    traceDistance
      (pureState (unitaryEquiv (idealAlgUnitary f U) φ))
      (partialTraceRight (robustAlgChannel f t U
        (pureState (prodState φ (ket (zeroBits m)))))) ≤ γ + δ := by
  classical
  let x := prodState φ (ket (zeroBits m))
  have hx_norm : ‖x‖ = 1 := by rw [norm_prodState, hφ, norm_ket, mul_one]
  let idealVec := unitaryEquiv (liftLeftUnitary (Fin m → Bool) (idealAlgUnitary f U)) x
  have hideal_eq : idealVec = prodState (unitaryEquiv (idealAlgUnitary f U) φ)
      (ket (zeroBits m)) := unitaryEquiv_liftLeftUnitary_prodState _ _ _
  have hideal_norm : ‖idealVec‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hx_norm]
  have hptr : partialTraceRight (pureState idealVec) =
      pureState (unitaryEquiv (idealAlgUnitary f U) φ) := by
    rw [hideal_eq]
    exact partialTraceRight_pureState_prodState _ (norm_ket _)
  rw [← hptr]
  refine (traceDistance_partialTraceRight_le _ _).trans ?_
  rw [robustAlgChannel_eq_avg]
  let Ω := Fin q → (Fin t → Bool) × (Fin t → Bool)
  let μ := Cslib.Probability.PMF.uniformOfFintype Ω
  have hsum_prob : ∑ ω : Ω, (μ ω).toReal = 1 := by
    simp [μ, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hideal_sum : pureState idealVec =
      ∑ ω : Ω, (((μ ω).toReal : ℝ) : ℂ) • pureState idealVec := by
    rw [← Finset.sum_smul]
    have hc : (∑ ω : Ω, (((μ ω).toReal : ℝ) : ℂ)) = 1 := by
      rw [show (∑ ω : Ω, (((μ ω).toReal : ℝ) : ℂ)) = ((∑ ω : Ω, (μ ω).toReal : ℝ) : ℂ) by
        push_cast; rfl, hsum_prob, Complex.ofReal_one]
    rw [hc, one_smul]
  conv_lhs => rw [hideal_sum]
  have hconj_pure : ∀ ω : Ω,
      densityConj (robustAlgUnitary f t U ω :
          Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
            ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ) (pureState x) =
        pureState (unitaryEquiv (robustAlgUnitary f t U ω) x) := fun ω =>
    densityConj_pureState _ _
  have hsum_pure : (∑ ω : Ω, (((μ ω).toReal : ℝ) : ℂ) •
        densityConj (robustAlgUnitary f t U ω :
          Matrix ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool))
            ((((Fin n → Bool) × (Fin m → Bool)) × T) × (Fin m → Bool)) ℂ) (pureState x)) =
      ∑ ω : Ω, (((μ ω).toReal : ℝ) : ℂ) •
        pureState (unitaryEquiv (robustAlgUnitary f t U ω) x) :=
    Finset.sum_congr rfl fun ω _ => by rw [hconj_pure ω]
  rw [hsum_pure]
  refine (traceDistance_sum_smul_le Finset.univ (fun ω => (μ ω).toReal)
    (fun ω _ => ENNReal.toReal_nonneg) _ _).trans ?_
  -- Split into good trajectories `G` (`‖idealVec - V'(ω) x‖ ≤ γ`) and bad trajectories `Gᶜ`.
  let G : Set Ω := {ω | ‖idealVec - unitaryEquiv (robustAlgUnitary f t U ω) x‖ ≤ γ}
  have hG_prob : 1 - δ ≤ (μ.toOuterMeasure G).toReal := by
    refine (prob_norm_robustAlg_sub_le f U hq hγ hδ0 hδ1 ht_bound).trans ?_
    apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    apply MeasureTheory.OuterMeasure.mono
    intro ω hω
    exact hω φ (le_of_eq hφ)
  have hbad_prob : (μ.toOuterMeasure Gᶜ).toReal ≤ δ := by
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ G
    linarith
  have hterm_le : ∀ ω : Ω,
      (μ ω).toReal * traceDistance (pureState idealVec)
          (pureState (unitaryEquiv (robustAlgUnitary f t U ω) x)) ≤
      (if ω ∈ G then (μ ω).toReal * γ else 0) + (if ω ∈ Gᶜ then (μ ω).toReal else 0) := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [hω, ↓reduceIte, Set.mem_compl_iff, not_true_eq_false, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hV'norm : ‖unitaryEquiv (robustAlgUnitary f t U ω) x‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, hx_norm]
      exact (traceDistance_pureState_le_norm_sub hideal_norm hV'norm).trans hω
    · have hωc : ω ∈ Gᶜ := hω
      simp only [hω, ↓reduceIte, hωc, zero_add]
      have hV'norm : ‖unitaryEquiv (robustAlgUnitary f t U ω) x‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, hx_norm]
      have hle1 := traceDistance_le_one (isDensityMatrix_pureState hideal_norm)
        (isDensityMatrix_pureState hV'norm)
      nlinarith [ENNReal.toReal_nonneg (a := μ ω)]
  calc ∑ ω : Ω, (μ ω).toReal * traceDistance (pureState idealVec)
          (pureState (unitaryEquiv (robustAlgUnitary f t U ω) x))
      ≤ ∑ ω : Ω, ((if ω ∈ G then (μ ω).toReal * γ else 0) +
          (if ω ∈ Gᶜ then (μ ω).toReal else 0)) := Finset.sum_le_sum fun ω _ => hterm_le ω
    _ = (∑ ω : Ω, if ω ∈ G then (μ ω).toReal * γ else 0) +
          (∑ ω : Ω, if ω ∈ Gᶜ then (μ ω).toReal else 0) := Finset.sum_add_distrib
    _ = (μ.toOuterMeasure G).toReal * γ + (μ.toOuterMeasure Gᶜ).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
        · refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl
    _ ≤ 1 * γ + δ := by
        have hG_le1 : (μ.toOuterMeasure G).toReal ≤ 1 := by
          have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ G
          exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans (by simp)
        nlinarith
    _ = γ + δ := by ring

/-! ### Theorem 2.1 (`thm: Informal Main Theorem`, `main.tex:238-241`) -/

/-- A `q`-query quantum algorithm accessing an oracle `O_f` for `f : {0, 1}^n → {0, 1}^m` with
workspace register `T` and final POVM readout in `Out`. -/
structure QuantumQueryAlgorithm (n m : ℕ) (T Out : Type*)
    [Fintype T] [DecidableEq T] [Fintype Out] where
  /-- Number of fault-free oracle queries `q`. -/
  queries : ℕ
  /-- Normalized initial state `|φ₀⟩_{ZBT}` (absorbing any initial unitary `U₀`). -/
  initState : EuclideanSpace ℂ (((Fin n → Bool) × (Fin m → Bool)) × T)
  /-- Normalization of `initState`. -/
  norm_init : ‖initState‖ = 1
  /-- Interleaved algorithm unitaries `U_1, …, U_q` on `((Z × B) × T)`. -/
  unitaries : Fin queries → unitaryGroup (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ
  /-- Final measurement POVM producing an outcome in `Out`. -/
  povm : POVM Out (((Fin n → Bool) × (Fin m → Bool)) × T)

/-- Output density matrix of the fault-free algorithm `A` on oracle `f`. -/
noncomputable def QuantumQueryAlgorithm.idealOutputState {n m : ℕ} {T Out : Type*}
    [Fintype T] [DecidableEq T] [Fintype Out]
    (A : QuantumQueryAlgorithm n m T Out) (f : (Fin n → Bool) → (Fin m → Bool)) :
    Matrix (((Fin n → Bool) × (Fin m → Bool)) × T)
      (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ :=
  pureState (unitaryEquiv (idealAlgUnitary f A.unitaries) A.initState)

/-- Probability that the fault-free algorithm `A` outputs an answer in `S` on oracle `f`. -/
noncomputable def QuantumQueryAlgorithm.idealAcceptProb {n m : ℕ} {T Out : Type*}
    [Fintype T] [DecidableEq T] [Fintype Out]
    (A : QuantumQueryAlgorithm n m T Out) (f : (Fin n → Bool) → (Fin m → Bool))
    (S : Finset Out) : ℝ :=
  ∑ a ∈ S, A.povm.densityProb (A.idealOutputState f) a

/-- Output density matrix (after discarding scratchpad `S`) of the robustified algorithm `A'`
with repetition parameter `t` on oracle `f`. Each oracle call uses `2t` queries to `O_{f, 1/2}`
(or noise-padded `O_{f, p}` for any `0 ≤ p ≤ 1/2`). -/
noncomputable def QuantumQueryAlgorithm.robustOutputState {n m : ℕ} {T Out : Type*}
    [Fintype T] [DecidableEq T] [Fintype Out]
    (A : QuantumQueryAlgorithm n m T Out) (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ) :
    Matrix (((Fin n → Bool) × (Fin m → Bool)) × T)
      (((Fin n → Bool) × (Fin m → Bool)) × T) ℂ :=
  partialTraceRight (robustAlgChannel f t A.unitaries
    (pureState (prodState A.initState (ket (zeroBits m)))))

/-- Probability that the robustified algorithm `A'` (single run, repetition parameter `t`) outputs
an answer in `S` on oracle `f`. -/
noncomputable def QuantumQueryAlgorithm.robustAcceptProb {n m : ℕ} {T Out : Type*}
    [Fintype T] [DecidableEq T] [Fintype Out]
    (A : QuantumQueryAlgorithm n m T Out) (f : (Fin n → Bool) → (Fin m → Bool)) (t : ℕ)
    (S : Finset Out) : ℝ :=
  ∑ a ∈ S, A.povm.densityProb (A.robustOutputState f t) a

/-- Total number of faulty-oracle queries `2 q t` made by a single run of `A'`. -/
def QuantumQueryAlgorithm.robustQueryCount {n m : ℕ} {T Out : Type*}
    [Fintype T] [DecidableEq T] [Fintype Out]
    (A : QuantumQueryAlgorithm n m T Out) (t : ℕ) : ℕ :=
  2 * A.queries * t

/-- Explicit repetition parameter `t(q, m, ε) = ⌈24 π² q² m² ln(8 q ε⁻¹) / ε²⌉₊` achieving
trace distance at most `ε` (`γ = δ = ε / 2`). -/
noncomputable def robustRepetitionCount (q m : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (6 * Real.pi ^ 2 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 *
    Real.log (4 * (q : ℝ) * (ε / 2)⁻¹) / (ε / 2) ^ 2)

/-- Asymptotic upper bound `2 q * robustRepetitionCount q m ε ≤ C(ε) * q³ m² ln q` for all
`q ≥ 2` and `m ≥ 1`. -/
theorem robustQueryCount_le_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ q m : ℕ, 2 ≤ q → 1 ≤ m →
      (2 * q * robustRepetitionCount q m ε : ℝ) ≤
        C * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) := by
  -- Use `ln(8 q / ε) = ln(8 / ε) + ln q ≤ (ln(8 / ε) / ln 2 + 1) * ln q` for `q ≥ 2`.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8e_ge : (1 : ℝ) ≤ 8 * ε⁻¹ := by
    have : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
    linarith
  have hlog8e_nonneg : 0 ≤ Real.log (8 * ε⁻¹) := Real.log_nonneg h8e_ge
  let K : ℝ := 48 * Real.pi ^ 2 / ε ^ 2 * (Real.log (8 * ε⁻¹) / Real.log 2 + 1) + 2 / Real.log 2
  refine ⟨K, by positivity, fun q m hq hm => ?_⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlog2 hlogq_ge
  have harg : 4 * (q : ℝ) * (ε / 2)⁻¹ = (8 * ε⁻¹) * (q : ℝ) := by field_simp; ring
  have hlog_split : Real.log (4 * (q : ℝ) * (ε / 2)⁻¹) ≤
      (Real.log (8 * ε⁻¹) / Real.log 2 + 1) * Real.log (q : ℝ) := by
    rw [harg, Real.log_mul (by positivity) (ne_of_gt hq_pos)]
    have h1 : Real.log (8 * ε⁻¹) ≤ Real.log (8 * ε⁻¹) / Real.log 2 * Real.log (q : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogq_ge hlog8e_nonneg
    linarith
  set X : ℝ := 6 * Real.pi ^ 2 * (q : ℝ) ^ 2 * (m : ℝ) ^ 2 *
    Real.log (4 * (q : ℝ) * (ε / 2)⁻¹) / (ε / 2) ^ 2
  have hX_nonneg : 0 ≤ X := by
    have hlog_nn : 0 ≤ Real.log (4 * (q : ℝ) * (ε / 2)⁻¹) := by
      rw [harg]
      exact Real.log_nonneg (by nlinarith)
    positivity
  have hceil : (robustRepetitionCount q m ε : ℝ) ≤ X + 1 :=
    (Nat.ceil_lt_add_one hX_nonneg).le
  have h2qX : 2 * (q : ℝ) * X ≤
      48 * Real.pi ^ 2 / ε ^ 2 * (Real.log (8 * ε⁻¹) / Real.log 2 + 1) *
        (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) := by
    have hXeq : 2 * (q : ℝ) * X =
        48 * Real.pi ^ 2 / ε ^ 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 *
          Real.log (4 * (q : ℝ) * (ε / 2)⁻¹) := by
      dsimp only [X]
      field_simp
      ring
    rw [hXeq]
    have hfac : 0 ≤ 48 * Real.pi ^ 2 / ε ^ 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 := by positivity
    calc 48 * Real.pi ^ 2 / ε ^ 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 *
            Real.log (4 * (q : ℝ) * (ε / 2)⁻¹)
        ≤ 48 * Real.pi ^ 2 / ε ^ 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 *
            ((Real.log (8 * ε⁻¹) / Real.log 2 + 1) * Real.log (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_split hfac
      _ = 48 * Real.pi ^ 2 / ε ^ 2 * (Real.log (8 * ε⁻¹) / Real.log 2 + 1) *
            (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) := by ring
  have h2q1 : 2 * (q : ℝ) ≤ 2 / Real.log 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) := by
    have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hq3 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hr : 1 ≤ Real.log (q : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogq_ge
    calc 2 * (q : ℝ)
        ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) / Real.log 2) := by nlinarith
      _ = 2 / Real.log 2 * (q : ℝ) * 1 * Real.log (q : ℝ) := by ring
      _ ≤ 2 / Real.log 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) := by
          have hqm : (q : ℝ) ≤ (q : ℝ) ^ 3 * (m : ℝ) ^ 2 := by nlinarith
          have h1 : 2 / Real.log 2 * (q : ℝ) * 1 ≤
              2 / Real.log 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
            have h2l : 0 ≤ 2 / Real.log 2 := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt hlogq_pos)
  calc (2 * q * robustRepetitionCount q m ε : ℝ)
      = 2 * (q : ℝ) * (robustRepetitionCount q m ε : ℝ) := by ring
    _ ≤ 2 * (q : ℝ) * (X + 1) := mul_le_mul_of_nonneg_left hceil (by positivity)
    _ = 2 * (q : ℝ) * X + 2 * (q : ℝ) := by ring
    _ ≤ 48 * Real.pi ^ 2 / ε ^ 2 * (Real.log (8 * ε⁻¹) / Real.log 2 + 1) *
          (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) +
          2 / Real.log 2 * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) := add_le_add h2qX h2q1
    _ = K * (q : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (q : ℝ) := by dsimp only [K]; ring

/-- **Theorem 2.1, General POVM / Relation Form (`thm: Informal Main Theorem`,
`main.tex:238-241`)**:
For any `ε ∈ (0, 1]`, there is an absolute constant `C > 0` (depending only on `ε`) such that for
any `n, m`, any known faulty-oracle error rate `0 ≤ p ≤ 1/2`, and any `q`-query quantum algorithm
`A` (`q ≥ 1`):
1. Noise padding simulates `O_{f, 1/2}` from `O_{f, p}` with at most one call per query;
2. With `t = robustRepetitionCount q m ε`, for every `f : {0, 1}^n → {0, 1}^m` and every
   acceptance set `S`, the robustified algorithm's output probability satisfies
   `|robustAcceptProb A f t S - idealAcceptProb A f S| ≤ ε`;
3. For all `q ≥ 2` and `m ≥ 1`, its total faulty-oracle query count `2 q t` satisfies
   `2 q t ≤ C * q³ m² ln q`. -/
theorem robustify_queryAlgorithm_approx {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} {T Out : Type*} [Fintype T] [DecidableEq T] [Fintype Out]
        (A : QuantumQueryAlgorithm n m T Out), 0 < A.queries →
        let t := robustRepetitionCount A.queries m ε
        (∀ (f : (Fin n → Bool) → (Fin m → Bool)) (S : Finset Out),
          |A.robustAcceptProb f t S - A.idealAcceptProb f S| ≤ ε) ∧
        (2 ≤ A.queries → 1 ≤ m →
          (A.robustQueryCount t : ℝ) ≤
            C * (A.queries : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (A.queries : ℝ)) ∧
        (∀ (f : (Fin n → Bool) → (Fin m → Bool)) {p : ℝ}, 0 ≤ p → p ≤ 1 / 2 →
          ∀ ρ, let r : ℝ := 1 - (2 * (1 - p))⁻¹
            0 ≤ r ∧ r ≤ 1 / 2 ∧
            ((1 - r : ℝ) : ℂ) • faultyOracleChannel f p ρ + (r : ℂ) • ρ =
              faultyOracleChannel f (1 / 2) ρ) := by
  obtain ⟨C, hCpos, hCasym⟩ := robustQueryCount_le_asymptotic hε0 hε1
  refine ⟨C, hCpos, fun {n m T Out} _ _ _ A hq => ?_⟩
  let t := robustRepetitionCount A.queries m ε
  refine ⟨fun f S => ?_, fun hq2 hm1 => by
      simpa [QuantumQueryAlgorithm.robustQueryCount] using hCasym A.queries m hq2 hm1,
    fun f {_p} hp0 hp1 ρ => noisePadding_faultyOracleChannel f hp0 hp1 ρ⟩
  have hγ : 0 < ε / 2 := by positivity
  have hδ1 : ε / 2 ≤ 1 := by linarith
  have ht_bound : 6 * Real.pi ^ 2 * (A.queries : ℝ) ^ 2 * (m : ℝ) ^ 2 *
      Real.log (4 * (A.queries : ℝ) * (ε / 2)⁻¹) / (ε / 2) ^ 2 ≤ (t : ℝ) := Nat.le_ceil _
  have htd := traceDistance_robustAlg_le f A.unitaries hq hγ hγ hδ1 ht_bound A.norm_init
  have hdens_ideal : IsDensityMatrix (A.idealOutputState f) :=
    isDensityMatrix_pureState (by rw [LinearIsometryEquiv.norm_map, A.norm_init])
  have hdens_rob : IsDensityMatrix (A.robustOutputState f t) :=
    (isDensityMatrix_robustAlgChannel f t A.unitaries
      (isDensityMatrix_pureState
        (by rw [norm_prodState, A.norm_init, norm_ket, mul_one]))).partialTraceRight
  have hpovm := A.povm.abs_sum_densityProb_sub_le_traceDistance S hdens_rob hdens_ideal
  rw [traceDistance_comm] at hpovm
  calc |A.robustAcceptProb f t S - A.idealAcceptProb f S|
      ≤ traceDistance (A.idealOutputState f) (A.robustOutputState f t) := hpovm
    _ ≤ ε / 2 + ε / 2 := htd
    _ = ε := by ring

/-- Three-way plurality vote on outcomes in `Out`: returns the majority outcome when at least two
of three runs agree, and the first outcome otherwise. -/
def plurality3 {Out : Type*} [DecidableEq Out] (a b c : Out) : Out :=
  if b = c then b else a

/-- Probability that three independent draws from a distribution `p` have `plurality3 = y`. -/
noncomputable def plurality3Prob {Out : Type*} [Fintype Out] [DecidableEq Out]
    (p : Out → ℝ) (y : Out) : ℝ :=
  ∑ a : Out, ∑ b : Out, ∑ c : Out, if plurality3 a b c = y then p a * p b * p c else 0

/-- Three-way plurality amplification: if a probability distribution `p` puts mass `p y ≥ 3/4` on
`y`, then three independent runs with plurality vote output `y` with probability at least
`27/32 ≥ 4/5`. -/
theorem plurality3Prob_ge_four_fifths {Out : Type*} [Fintype Out] [DecidableEq Out]
    {p : Out → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {y : Out} (hy : (3 / 4 : ℝ) ≤ p y) :
    (4 / 5 : ℝ) ≤ plurality3Prob p y := by
  -- Lower bound by keeping the 4 winning patterns where at least two coordinates equal `y`:
  -- `(y, y, y)`, `(y, y, c ≠ y)`, `(y, b ≠ y, y)`, `(a ≠ y, y, y)`.
  have hsub :
      (∑ a : Out, ∑ b : Out, ∑ c : Out,
        if (a = y ∧ b = y) ∨ (a = y ∧ b ≠ y ∧ c = y) ∨ (a ≠ y ∧ b = y ∧ c = y) then
          p a * p b * p c else 0) ≤ plurality3Prob p y := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    by_cases hcond : (a = y ∧ b = y) ∨ (a = y ∧ b ≠ y ∧ c = y) ∨ (a ≠ y ∧ b = y ∧ c = y)
    · have hplur : plurality3 a b c = y := by
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, hby, rfl⟩ | ⟨hay, rfl, rfl⟩
        · unfold plurality3; split_ifs with hbc <;> simp [hbc]
        · unfold plurality3; rw [ite_eq_right hby]
        · unfold plurality3; rw [ite_eq_left rfl]
      rw [ite_eq_left hcond, ite_eq_left hplur]
    · rw [ite_eq_right hcond]
      split_ifs
      · exact mul_nonneg (mul_nonneg (hp_nn a) (hp_nn b)) (hp_nn c)
      · exact le_rfl
  -- Evaluate the exact winning sum = `p y ^ 2 * (3 - 2 * p y)`.
  have hnot : ∑ a : Out, (if a ≠ y then p a else 0) = 1 - p y := by
    have hsplit : ∑ a : Out, p a =
        (∑ a : Out, if a = y then p a else 0) + (∑ a : Out, if a ≠ y then p a else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by by_cases h : a = y <;> simp [h]
    have hsingle : ∑ a : Out, (if a = y then p a else 0) = p y := by simp
    linarith
  have heval :
      (∑ a : Out, ∑ b : Out, ∑ c : Out,
        if (a = y ∧ b = y) ∨ (a = y ∧ b ≠ y ∧ c = y) ∨ (a ≠ y ∧ b = y ∧ c = y) then
          p a * p b * p c else 0) =
      p y ^ 2 * (3 - 2 * p y) := by
    have hsplit_term : ∀ a b c : Out,
        (if (a = y ∧ b = y) ∨ (a = y ∧ b ≠ y ∧ c = y) ∨ (a ≠ y ∧ b = y ∧ c = y) then
          p a * p b * p c else 0) =
        (if a = y ∧ b = y then p a * p b * p c else 0) +
        (if a = y ∧ b ≠ y ∧ c = y then p a * p b * p c else 0) +
        (if a ≠ y ∧ b = y ∧ c = y then p a * p b * p c else 0) := by
      intro a b c
      by_cases ha : a = y <;> by_cases hb : b = y <;> by_cases hc : c = y <;> simp [ha, hb, hc]
    simp only [hsplit_term, Finset.sum_add_distrib]
    have h1 : (∑ a : Out, ∑ b : Out, ∑ c : Out,
        if a = y ∧ b = y then p a * p b * p c else 0) = p y ^ 2 := by
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single y]
        · simp only [true_and, ↓reduceIte, ← Finset.mul_sum, hp_sum, mul_one, sq]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ y) h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ y) h
    have h2 : (∑ a : Out, ∑ b : Out, ∑ c : Out,
        if a = y ∧ b ≠ y ∧ c = y then p a * p b * p c else 0) = p y ^ 2 * (1 - p y) := by
      rw [Finset.sum_eq_single y]
      · simp only [true_and]
        have hinner : ∀ b : Out, (∑ c : Out, if b ≠ y ∧ c = y then p y * p b * p c else 0) =
            if b ≠ y then p y ^ 2 * p b else 0 := by
          intro b
          rw [Finset.sum_eq_single y]
          · by_cases hb : b ≠ y <;> simp [hb]; ring
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ y) h
        simp only [hinner]
        calc ∑ b : Out, (if b ≠ y then p y ^ 2 * p b else 0)
            = p y ^ 2 * ∑ b : Out, (if b ≠ y then p b else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          _ = p y ^ 2 * (1 - p y) := by rw [hnot]
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ y) h
    have h3 : (∑ a : Out, ∑ b : Out, ∑ c : Out,
        if a ≠ y ∧ b = y ∧ c = y then p a * p b * p c else 0) = p y ^ 2 * (1 - p y) := by
      have hinner : ∀ a : Out,
          (∑ b : Out, ∑ c : Out, if a ≠ y ∧ b = y ∧ c = y then p a * p b * p c else 0) =
          if a ≠ y then p y ^ 2 * p a else 0 := by
        intro a
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single y]
          · by_cases ha : a ≠ y <;> simp [ha]; ring
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ y) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ y) h
      simp only [hinner]
      calc ∑ a : Out, (if a ≠ y then p y ^ 2 * p a else 0)
          = p y ^ 2 * ∑ a : Out, (if a ≠ y then p a else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        _ = p y ^ 2 * (1 - p y) := by rw [hnot]
    rw [h1, h2, h3]
    ring
  rw [heval] at hsub
  have hy_le1 : p y ≤ 1 := by
    rw [← hp_sum]
    exact Finset.single_le_sum (fun a _ => hp_nn a) (Finset.mem_univ y)
  have hpoly : (4 / 5 : ℝ) ≤ p y ^ 2 * (3 - 2 * p y) := by
    have hfact : p y ^ 2 * (3 - 2 * p y) - 27 / 32 =
        (p y - 3 / 4) * (-2 * p y ^ 2 + (3 / 2 : ℝ) * p y + 9 / 8) := by ring
    have hquad : 0 ≤ -2 * p y ^ 2 + (3 / 2 : ℝ) * p y + 9 / 8 := by nlinarith
    have h27 : (27 / 32 : ℝ) ≤ p y ^ 2 * (3 - 2 * p y) := by nlinarith
    linarith
  exact hpoly.trans hsub

/-- **Theorem 2.1, Exact Bounded-Error (`4/5 → 4/5`) Form for Function/Decision Problems
(`thm: Informal Main Theorem`, `main.tex:238-241` & Footnote 1 `main.tex:181`)**:
There exists a universal constant `C > 0` such that for any `n, m`, any known faulty-oracle error
rate `0 ≤ p ≤ 1/2`, any function problem `P : ((Fin n → Bool) → (Fin m → Bool)) → Out` on a domain
`D`, and any bounded-error `q`-query quantum algorithm `A` (`q ≥ 1`) computing `P(f)` with
probability at least `4/5` for all `f ∈ D`:
taking 3 independent runs of `A'` at `t = robustRepetitionCount q m (1/20)` with plurality vote
computes `P(f)` with probability at least `4/5` for all `f ∈ D`, making `6 q t` queries to
noise-padded `O_{f, p}`, with `6 q t ≤ C * q³ m² ln q` for all `q ≥ 2` and `m ≥ 1`. -/
theorem robustify_boundedError_function :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n m : ℕ} {T Out : Type*} [Fintype T] [DecidableEq T] [Fintype Out] [DecidableEq Out]
        (D : Set ((Fin n → Bool) → (Fin m → Bool)))
        (P : ((Fin n → Bool) → (Fin m → Bool)) → Out)
        (A : QuantumQueryAlgorithm n m T Out), 0 < A.queries →
        (∀ f ∈ D, (4 / 5 : ℝ) ≤ A.idealAcceptProb f {P f}) →
        let t := robustRepetitionCount A.queries m (1 / 20)
        (∀ f ∈ D, (4 / 5 : ℝ) ≤
          plurality3Prob (fun a => A.povm.densityProb (A.robustOutputState f t) a) (P f)) ∧
        (2 ≤ A.queries → 1 ≤ m →
          (3 * A.robustQueryCount t : ℝ) ≤
            C * (A.queries : ℝ) ^ 3 * (m : ℝ) ^ 2 * Real.log (A.queries : ℝ)) := by
  obtain ⟨C₀, hC₀pos, happrox⟩ := robustify_queryAlgorithm_approx (ε := 1 / 20)
    (by norm_num) (by norm_num)
  refine ⟨3 * C₀, by positivity, fun {n m T Out} _ _ _ _ D P A hq hsolve => ?_⟩
  have ⟨herr, hquery, _⟩ := happrox A hq
  let t := robustRepetitionCount A.queries m (1 / 20)
  refine ⟨fun f hf => ?_, fun hq2 hm1 => ?_⟩
  · have hdens : IsDensityMatrix (A.robustOutputState f t) :=
      (isDensityMatrix_robustAlgChannel f t A.unitaries
        (isDensityMatrix_pureState
          (by rw [norm_prodState, A.norm_init, norm_ket, mul_one]))).partialTraceRight
    have hnn : ∀ a : Out, 0 ≤ A.povm.densityProb (A.robustOutputState f t) a := fun a =>
      A.povm.densityProb_nonneg hdens.posSemidef a
    have hsum : ∑ a : Out, A.povm.densityProb (A.robustOutputState f t) a = 1 := by
      rw [A.povm.sum_densityProb, hdens.trace_eq_one, Complex.one_re]
    have hdiff := herr f {P f}
    have hideal := hsolve f hf
    have hprob34 : (3 / 4 : ℝ) ≤ A.povm.densityProb (A.robustOutputState f t) (P f) := by
      have hsingle_rob : A.robustAcceptProb f t {P f} =
          A.povm.densityProb (A.robustOutputState f t) (P f) := by
        simp [QuantumQueryAlgorithm.robustAcceptProb]
      rw [hsingle_rob] at hdiff
      linarith [(abs_le.mp hdiff).1]
    exact plurality3Prob_ge_four_fifths hnn hsum hprob34
  · have hqbound := hquery hq2 hm1
    linarith

/-! ### Non-degenerate intended-domain joint non-vacuity witness -/

/-- Joint non-vacuity witness on a non-degenerate intended-domain instance (`n = 2, m = 2, q = 2,
T = Bool, Out = Bool, p = 1/3`, non-constant multi-bit function `f`, non-identity unitaries `U`,
computational-basis POVM): simultaneously inhabits the hypotheses of Theorem 6.1, Corollary 6.2,
and Theorem 2.1. -/
theorem main_theorems_nonvacuous :
    ∃ (f : (Fin 2 → Bool) → (Fin 2 → Bool))
      (A : QuantumQueryAlgorithm 2 2 Bool Bool)
      (p : ℝ),
      f (fun _ => false) ≠ f (fun _ => true) ∧
      A.queries = 2 ∧
      0 ≤ p ∧ p ≤ 1 / 2 ∧
      let t := robustRepetitionCount A.queries 2 (1 / 20)
      traceDistance (A.idealOutputState f) (A.robustOutputState f t) ≤ 1 / 20 ∧
      |A.robustAcceptProb f t {true} - A.idealAcceptProb f {true}| ≤ 1 / 20 := by
  let f : (Fin 2 → Bool) → (Fin 2 → Bool) := fun z i => if i = 0 then z 0 else xor (z 1) (z 0)
  let U0 : unitaryGroup (((Fin 2 → Bool) × (Fin 2 → Bool)) × Bool) ℂ :=
    liftRightGeneralUnitary ((Fin 2 → Bool) × (Fin 2 → Bool)) pauliXUnitary
  let M : POVM Bool (((Fin 2 → Bool) × (Fin 2 → Bool)) × Bool) :=
    POVM.basis.map (fun p => p.2)
  let A : QuantumQueryAlgorithm 2 2 Bool Bool :=
    { queries := 2
      initState := ket ((zeroBits 2, zeroBits 2), false)
      norm_init := norm_ket _
      unitaries := fun _ => U0
      povm := M }
  have hf_nc : f (fun _ => false) ≠ f (fun _ => true) := by
    intro h
    have h0 := congrFun h 0
    simp [f] at h0
  refine ⟨f, A, 1 / 3, hf_nc, rfl, by norm_num, by norm_num, ?_, ?_⟩
  · have ht_bound : 6 * Real.pi ^ 2 * (A.queries : ℝ) ^ 2 * (2 : ℝ) ^ 2 *
        Real.log (4 * (A.queries : ℝ) * ((1 / 20 : ℝ) / 2)⁻¹) / ((1 / 20 : ℝ) / 2) ^ 2 ≤
        (robustRepetitionCount A.queries 2 (1 / 20) : ℝ) := Nat.le_ceil _
    have htd := traceDistance_robustAlg_le f A.unitaries (by decide : 0 < A.queries)
      (γ := (1 / 20 : ℝ) / 2) (δ := (1 / 20 : ℝ) / 2)
      (by norm_num) (by norm_num) (by norm_num) ht_bound A.norm_init
    change traceDistance
        (pureState (unitaryEquiv (idealAlgUnitary f A.unitaries) A.initState))
        (partialTraceRight (robustAlgChannel f (robustRepetitionCount A.queries 2 (1 / 20))
          A.unitaries (pureState (prodState A.initState (ket (zeroBits 2)))))) ≤ 1 / 20
    linarith
  · obtain ⟨_, _, hmain⟩ := robustify_queryAlgorithm_approx (ε := 1 / 20)
      (by norm_num) (by norm_num)
    exact (hmain A (by decide)).1 f {true}

end Papers.arxiv_2411_04931
