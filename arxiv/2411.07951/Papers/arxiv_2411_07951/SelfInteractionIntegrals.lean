module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.AnsatzIntegrals

/-!
# Multi-Bubble `O(δ_β²)` Self-Interaction Remainder and `I₁` Expansions

Proves the `O(δ_β²)` multi-bubble remainder bound (`integral_V_pow_six_rem_le`) and the sharp
`I₁` self-interaction expansion (`integral_V_pow_five_sub_sum_mul_Zkt_sub_le`) required by
Propositions `\ref{P.expansion2}` and `\ref{P.reduction3}` for Fernández–Medina–Pistoia
(*Blowing-up solutions to competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.integral_V_pow_six_rem_le`:
  remainder bound `∫_{ℝ³} (V⁶ - ∑ U_{t,j}⁶ - 6 ∑_{j ≠ i} U_{t,j}⁵ U_{t,i}) = O(δ_β²)`.
* `integral_V_pow_five_sub_sum_mul_Zkt_sub_le`:
  sharp `I₁` expansion `∫_{ℝ³} (V⁵ - ∑ U_{t,j}⁵) Z_{k,t} = \tilde{\mathtt{c}}_1 t δ_β + O(δ_β²)`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.expansion2}` (L1300–1301): `integral_V_pow_six_rem_le`.
  * Proposition `\ref{P.reduction3}` (L1701–1717): `integral_V_pow_five_sub_sum_mul_Zkt_sub_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. `O(δ_β²)` Multi-Bubble Remainder and `I₁` Expansions -/

/-- Finite-sum `L^p` membership on `(ℝ³, volume)`. -/
theorem memLp_finset_sum_fn {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    {f : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p volume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).ae_eq (ae_of_all _ fun x ↦ (Finset.sum_insert ha).symm)

/-- Finite-sum integrability on any measure space. -/
theorem integrable_finset_sum_fn {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha])

/-- Finite-sum linearity of Bochner integral on any measure space. -/
theorem integral_finset_sum_fn {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h_eq : (∫ x, ∑ i ∈ insert a s, f i x ∂μ) =
        ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_insert ha)
    rw [h_eq, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Linearity of set Bochner integral for three summands. -/
theorem setIntegral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ : α → ℝ} (h1 : IntegrableOn f₁ s μ) (h2 : IntegrableOn f₂ s μ)
    (h3 : IntegrableOn f₃ s μ) :
    (∫ x in s, (f₁ x + f₂ x + f₃ x) ∂μ) =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) + ∫ x in s, f₃ x ∂μ := by
  have h12 : IntegrableOn (fun x ↦ f₁ x + f₂ x) s μ := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2]

/-- Linearity of set Bochner integral for four summands. -/
theorem setIntegral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h1 : IntegrableOn f₁ s μ) (h2 : IntegrableOn f₂ s μ)
    (h3 : IntegrableOn f₃ s μ) (h4 : IntegrableOn f₄ s μ) :
    (∫ x in s, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ) =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) + (∫ x in s, f₃ x ∂μ) + ∫ x in s, f₄ x ∂μ := by
  have h123 : IntegrableOn (fun x ↦ f₁ x + f₂ x + f₃ x) s μ := (h1.add h2).add h3
  rw [integral_add h123 h4, setIntegral_add3 h1 h2 h3]

/-- Linearity of set Bochner integral for five summands. -/
theorem setIntegral_add5 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (h1 : IntegrableOn f₁ s μ) (h2 : IntegrableOn f₂ s μ)
    (h3 : IntegrableOn f₃ s μ) (h4 : IntegrableOn f₄ s μ) (h5 : IntegrableOn f₅ s μ) :
    (∫ x in s, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) ∂μ) =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) + (∫ x in s, f₃ x ∂μ) +
        (∫ x in s, f₄ x ∂μ) + ∫ x in s, f₅ x ∂μ := by
  have h1234 : IntegrableOn (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) s μ :=
    ((h1.add h2).add h3).add h4
  rw [integral_add h1234 h5, setIntegral_add4 h1 h2 h3 h4]

private lemma pv_omega1_six_le (k : ℕ) (hk : 2 ≤ k) {m : ℕ} (hm : m ≤ 4)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let _ : NeZero k := ⟨by omega⟩
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∫ x in Omega1 k t β,
          Utj k t β 0 x ^ m * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 - m) ≤
        C * deltaBeta β ^ 2 := by
  let _ : NeZero k := ⟨by omega⟩
  have hm_le6 : (m : ℝ) + ((6 - m : ℕ) : ℝ) = 6 := by
    rw [Nat.cast_sub (by omega : m ≤ 6)]; ring
  obtain ⟨C₀, hC₀, hbd⟩ := lemma_PremoselliVetois_fixed_k k hk
    (ν := (m : ℝ)) (γ := ((6 - m : ℕ) : ℝ)) (Nat.cast_nonneg m) (Nat.cast_nonneg _)
    hm_le6.le ha hab
  let M_f : ℝ := 1 + max ((k : ℝ) ^ ((m : ℝ) - 3)) 1
  have hMf : 0 < M_f := by dsimp only [M_f]; positivity
  refine ⟨C₀ * M_f, mul_pos hC₀ hMf, fun {β} hβ {t} ht ↦ ?_⟩
  have h_eq : ∫ x in Omega1 k t β,
      Utj k t β 0 x ^ m * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 - m) =
      ∫ x in Omega1 k t β,
        U x ^ (6 - (m : ℝ) - ((6 - m : ℕ) : ℝ)) * Utj k t β 0 x ^ (m : ℝ) *
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ ((6 - m : ℕ) : ℝ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [show 6 - (m : ℝ) - ((6 - m : ℕ) : ℝ) = 0 by linarith, Real.rpow_zero, one_mul,
        Real.rpow_natCast, Real.rpow_natCast])
  rw [h_eq]
  refine (hbd hβ ht).trans ?_
  let δ := deltaBeta β
  have hδ : 0 < δ := deltaBeta_pos hβ
  have hδ1 : δ ≤ 1 :=
    (deltaBeta_lt_exp_neg_two hβ).le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hδ3 : δ ^ (((m : ℝ) + ((6 - m : ℕ) : ℝ)) / 2) ≤ δ ^ 2 := by
    rw [hm_le6, show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [sq_nonneg δ]
  have hf2_le : f2 δ k (m : ℝ) ((6 - m : ℕ) : ℝ) ≤
      max ((k : ℝ) ^ ((m : ℝ) - 3)) 1 * δ ^ 2 := by
    rw [f2_def]
    split_ifs with hlt3 heq3
    · rw [hm_le6, show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
      calc δ ^ 3 * (k : ℝ) ^ ((m : ℝ) - 3)
          ≤ δ ^ 2 * max ((k : ℝ) ^ ((m : ℝ) - 3)) 1 :=
            mul_le_mul h1 (le_max_left _ _) (by positivity) (sq_nonneg δ)
        _ = _ := mul_comm _ _
    · have hlog_inv : -Real.log δ = Real.log (δ⁻¹) := (Real.log_inv δ).symm
      have hδ_log : δ * |Real.log δ| ≤ 1 := by
        rw [abs_log_deltaBeta_eq_neg_log hβ, hlog_inv]
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
        calc δ * Real.log δ⁻¹ ≤ δ * (δ⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hδ.le
          _ = 1 - δ := by field_simp [hδ.ne']
          _ ≤ 1 := by linarith
      have hm3 : m = 3 := by exact_mod_cast heq3
      subst hm3
      rw [show (3 + ((6 - 3 : ℕ) : ℝ)) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc δ ^ 3 * |Real.log δ| = δ ^ 2 * (δ * |Real.log δ|) := by ring
        _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hδ_log (sq_nonneg δ)
        _ ≤ max ((k : ℝ) ^ (((3 : ℕ) : ℝ) - 3)) 1 * δ ^ 2 := by
            nlinarith [sq_nonneg δ, le_max_right ((k : ℝ) ^ (((3 : ℕ) : ℝ) - 3)) 1]
    · have hm4 : m = 4 := by
        have : 3 ≤ m := by exact_mod_cast not_lt.mp hlt3
        have : m ≠ 3 := fun h ↦ heq3 (by exact_mod_cast h)
        omega
      subst hm4
      rw [show (3 : ℝ) + (((6 - 4 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)) / 2 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      nlinarith [sq_nonneg δ, le_max_right ((k : ℝ) ^ (((4 : ℕ) : ℝ) - 3)) 1]
  calc C₀ * (δ ^ (((m : ℝ) + ((6 - m : ℕ) : ℝ)) / 2) + f2 δ k (m : ℝ) ((6 - m : ℕ) : ℝ))
      ≤ C₀ * (δ ^ 2 + max ((k : ℝ) ^ ((m : ℝ) - 3)) 1 * δ ^ 2) := by gcongr
    _ = C₀ * M_f * δ ^ 2 := by dsimp only [M_f]; ring

/-- Integrability of any product of six `L⁶(ℝ³)` functions. -/
theorem integrable_six_L6 {f₁ f₂ f₃ f₄ f₅ f₆ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h1 : MemLp f₁ 6 volume) (h2 : MemLp f₂ 6 volume) (h3 : MemLp f₃ 6 volume)
    (h4 : MemLp f₄ 6 volume) (h5 : MemLp f₅ 6 volume) (h6 : MemLp f₆ 6 volume) :
    Integrable (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x * f₅ x * f₆ x) volume := by
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have h15 := memLp_dual_of_five_memLp_six h1 h2 h3 h4 h5
  have h6' : MemLp f₆ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rwa [Sobolev.ofReal_sobolevConjugate_three_two]
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 h15 h6')

/-- Remainder bound for `V⁶` (`\ref{P.expansion2}`, L1300–1301):
`∫_{ℝ³} (V⁶ - ∑_j U_{t,j}⁶ - 6 ∑_{j ≠ i} U_{t,j}⁵ U_{t,i}) dx = O(δ_β²)` uniformly on `[a, b]`. -/
theorem integral_V_pow_six_rem_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      |∫ x, (V k t β x ^ 6 - (∑ j : Fin k, Utj k t β j x ^ 6) -
          6 * ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x)| ≤
        C * deltaBeta β ^ 2 := by
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  obtain ⟨β₀, hβ₀_lt, hβ₀⟩ := exists_beta_small_eps hk hb
  obtain ⟨C0, hC0, hPV0⟩ := pv_omega1_six_le k hk (m := 0) (by omega) ha hab
  obtain ⟨C1, hC1, hPV1⟩ := pv_omega1_six_le k hk (m := 1) (by omega) ha hab
  obtain ⟨C2, hC2, hPV2⟩ := pv_omega1_six_le k hk (m := 2) (by omega) ha hab
  obtain ⟨C3, hC3, hPV3⟩ := pv_omega1_six_le k hk (m := 3) (by omega) ha hab
  obtain ⟨C4, hC4, hPV4⟩ := pv_omega1_six_le k hk (m := 4) (by omega) ha hab
  let C_tot : ℝ := (k : ℝ) *
    (15 * C4 + 20 * C3 + 15 * C2 + (6 + 6 * (k : ℝ)) * C1 + (1 + 7 * (k : ℝ)) * C0)
  refine ⟨β₀, hβ₀_lt, C_tot + 1, by dsimp only [C_tot]; positivity, fun {β} hβ_le {t} ht ↦ ?_⟩
  obtain ⟨hβ, hbδ⟩ := hβ₀ hβ_le
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  have htδ_lt1 : t * deltaBeta β < 1 := by
    have hr₀ : (2 * (k : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
      exact one_div_le_one_div_of_le two_pos (by linarith)
    linarith [(mul_le_mul_of_nonneg_right ht.2 hδ0.le).trans hbδ]
  let remFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    V k t β x ^ 6 - (∑ j : Fin k, Utj k t β j x ^ 6) -
      6 * ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x
  have h_mem6_U : ∀ j : Fin k, MemLp (Utj k t β j) 6 volume := fun j ↦ by
    have : Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) := funext (Utj_def k t β j)
    rw [this]; exact memLp_bubble (mul_pos ht0 hδ0) _
  have h_mem6_V : MemLp (V k t β) 6 volume := memLp_V ht0 hβ
  have h_int_rem : Integrable remFn volume := by
    have hV6 : Integrable (fun x ↦ V k t β x ^ 6) volume :=
      (integrable_six_L6 h_mem6_V h_mem6_V h_mem6_V h_mem6_V h_mem6_V h_mem6_V).congr
        (ae_of_all _ fun x ↦ by dsimp only; ring)
    have hU6 : Integrable (fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 6) volume :=
      integrable_finset_sum_fn _ fun j _ ↦
        (integrable_six_L6 (h_mem6_U j) (h_mem6_U j) (h_mem6_U j)
          (h_mem6_U j) (h_mem6_U j) (h_mem6_U j)).congr (ae_of_all _ fun x ↦ by dsimp only; ring)
    have hOff : Integrable
        (fun x ↦ ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x)
        volume :=
      integrable_finset_sum_fn _ fun j _ ↦ integrable_finset_sum_fn _ fun i _ ↦
        (integrable_six_L6 (h_mem6_U j) (h_mem6_U j) (h_mem6_U j)
          (h_mem6_U j) (h_mem6_U j) (h_mem6_U i)).congr (ae_of_all _ fun x ↦ by dsimp only; ring)
    exact (hV6.sub hU6).sub (hOff.const_mul 6)
  have h_symm_rem : ∀ x, remFn (rot (2 * Real.pi / k) x) = remFn x := fun x ↦ by
    dsimp only [remFn]
    have h_u6 : (∑ j : Fin k, Utj k t β j (rot (2 * Real.pi / k) x) ^ 6) =
        ∑ j : Fin k, Utj k t β j x ^ 6 := by
      have h := sum_Utj_rpow_rot_eq (k := k) (by omega) t β 6 x
      simpa only [Real.rpow_ofNat] using h
    have h_off : (∑ j : Fin k, ∑ i ∈ Finset.univ.erase j,
          Utj k t β j (rot (2 * Real.pi / k) x) ^ 5 * Utj k t β i (rot (2 * Real.pi / k) x)) =
        ∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x := by
      let aStep : Fin k := ⟨1 % k, Nat.mod_lt 1 (by omega)⟩
      simp_rw [Utj_rot_eq (k := k) (by omega)]
      refine Finset.sum_bij (fun j _ ↦ j - aStep) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun j _ ↦ ⟨j + aStep, Finset.mem_univ _, add_sub_cancel_right j aStep⟩) fun j _ ↦ ?_
      refine Finset.sum_bij (fun i _ ↦ i - aStep) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
        (fun _ _ ↦ rfl)
      · intro i hi
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (sub_left_inj.mp h), Finset.mem_univ _⟩
      · intro i hi
        exact ⟨i + aStep, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hi).1
            (by simpa [add_sub_cancel_right] using congrArg (· - aStep) h), Finset.mem_univ _⟩,
          add_sub_cancel_right i aStep⟩
    rw [V_rot_eq (k := k) (by omega), h_u6, h_off]
  change |∫ x, remFn x| ≤ (C_tot + 1) * deltaBeta β ^ 2
  rw [integral_rot_symm_eq_mul_Omega1_of_integrable hk ht0 hβ htδ_lt1 h_int_rem
    (ae_of_all _ h_symm_rem), abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have hpt : ∀ x, |remFn x| ≤
      15 * (Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 2) +
      20 * (Utj k t β 0 x ^ 3 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 3) +
      15 * (Utj k t β 0 x ^ 2 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 4) +
      (6 + 6 * (k : ℝ)) * (Utj k t β 0 x ^ 1 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 5) +
      (1 + 7 * (k : ℝ)) *
        (Utj k t β 0 x ^ 0 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 6) := fun x ↦ by
    let A := Utj k t β 0 x
    let S := ∑ j ∈ Finset.univ.erase 0, Utj k t β j x
    have hA : 0 ≤ A := Utj_nonneg ht0.le hβ 0 x
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
    have h_le_S : ∀ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ≤ S := fun j hj ↦
      Finset.single_le_sum (fun i _ ↦ Utj_nonneg ht0.le hβ i x) hj
    have hV : V k t β x = A + S := V_eq_Utj_zero_add_sum t β x
    have hU6_split : (∑ j : Fin k, Utj k t β j x ^ 6) =
        A ^ 6 + ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 6 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    have hU6_tail_nn : 0 ≤ ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 6 :=
      Finset.sum_nonneg fun j _ ↦ pow_nonneg (Utj_nonneg ht0.le hβ j x) 6
    have hU6_tail_le : (∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 6) ≤ (k : ℝ) * S ^ 6 := by
      refine (Finset.sum_le_sum fun j hj ↦
        pow_le_pow_left₀ (Utj_nonneg ht0.le hβ j x) (h_le_S j hj) 6).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)) (pow_nonneg hS 6)
    have hOff_split :
        (∑ j : Fin k, ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x) =
        A ^ 5 * S + ∑ j ∈ Finset.univ.erase 0,
          ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k)), ← Finset.mul_sum]
    have hOff_tail_nn : 0 ≤ ∑ j ∈ Finset.univ.erase 0,
        ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg (Utj_nonneg ht0.le hβ j x) 5) (Utj_nonneg ht0.le hβ i x)
    have hOff_tail_le : (∑ j ∈ Finset.univ.erase 0,
        ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x) ≤
        (k : ℝ) * (S ^ 5 * (A + S)) := by
      have hj_le : ∀ j ∈ Finset.univ.erase (0 : Fin k),
          (∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x) ≤ S ^ 5 * (A + S) :=
        fun j hj ↦ by
          rw [← Finset.mul_sum]
          have hi_sum : (∑ i ∈ Finset.univ.erase j, Utj k t β i x) ≤ A + S := by
            rw [← hV, V_def]
            exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ Utj_nonneg ht0.le hβ i x
          exact mul_le_mul (pow_le_pow_left₀ (Utj_nonneg ht0.le hβ j x) (h_le_S j hj) 5) hi_sum
            (Finset.sum_nonneg fun i _ ↦ Utj_nonneg ht0.le hβ i x) (pow_nonneg hS 5)
      refine (Finset.sum_le_sum hj_le).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
        (mul_nonneg (pow_nonneg hS 5) (add_nonneg hA hS))
    have h_alg : remFn x =
        (15 * A ^ 4 * S ^ 2 + 20 * A ^ 3 * S ^ 3 + 15 * A ^ 2 * S ^ 4 + 6 * A * S ^ 5 + S ^ 6) -
          (∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 6) -
          6 * ∑ j ∈ Finset.univ.erase 0,
            ∑ i ∈ Finset.univ.erase j, Utj k t β j x ^ 5 * Utj k t β i x := by
      dsimp only [remFn]; rw [hV, hU6_split, hOff_split]; ring
    change |remFn x| ≤
      15 * (A ^ 4 * S ^ 2) + 20 * (A ^ 3 * S ^ 3) + 15 * (A ^ 2 * S ^ 4) +
      (6 + 6 * (k : ℝ)) * (A ^ 1 * S ^ 5) + (1 + 7 * (k : ℝ)) * (A ^ 0 * S ^ 6)
    rw [h_alg, abs_le]
    have h15_4 : 0 ≤ A ^ 4 * S ^ 2 := by positivity
    have h20_3 : 0 ≤ A ^ 3 * S ^ 3 := by positivity
    have h15_2 : 0 ≤ A ^ 2 * S ^ 4 := by positivity
    have h6_1 : 0 ≤ A * S ^ 5 := by positivity
    have h1_0 : 0 ≤ S ^ 6 := by positivity
    have h_kAS : 0 ≤ (k : ℝ) * (A * S ^ 5) := by positivity
    have h_kS6 : 0 ≤ (k : ℝ) * S ^ 6 := by positivity
    rw [pow_one, pow_zero, one_mul]
    constructor <;> nlinarith
  have hi_pv (m : ℕ) (hm : m ≤ 4) : IntegrableOn
      (fun x ↦ Utj k t β 0 x ^ m * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 - m))
      (Omega1 k t β) volume := by
    have h0 := integrableOn_Omega1_PremoselliVetois hk (ν := (m : ℝ)) (γ := ((6 - m : ℕ) : ℝ))
      (Nat.cast_nonneg m) (Nat.cast_nonneg _)
      (by rw [Nat.cast_sub (by omega : m ≤ 6)]; push_cast; linarith) ht0 hβ
    exact h0.congr_fun (fun x _ ↦ by
      dsimp only
      rw [show 6 - (m : ℝ) - ((6 - m : ℕ) : ℝ) = 0 by
        rw [Nat.cast_sub (by omega : m ≤ 6)]; push_cast; ring,
        Real.rpow_zero, one_mul, Real.rpow_natCast, Real.rpow_natCast])
      (measurableSet_Omega1 k t β)
  have hi4 := hi_pv 4 (by omega); have hi3 := hi_pv 3 (by omega)
  have hi2' := hi_pv 2 (by omega); have hi1 := hi_pv 1 (by omega)
  have hi0 := hi_pv 0 (by omega)
  have h_dom_int : IntegrableOn (fun x ↦
      15 * (Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 2) +
      20 * (Utj k t β 0 x ^ 3 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 3) +
      15 * (Utj k t β 0 x ^ 2 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 4) +
      (6 + 6 * (k : ℝ)) * (Utj k t β 0 x ^ 1 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 5) +
      (1 + 7 * (k : ℝ)) * (Utj k t β 0 x ^ 0 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 6))
      (Omega1 k t β) volume :=
    ((((hi4.const_mul 15).add (hi3.const_mul 20)).add (hi2'.const_mul 15)).add
      (hi1.const_mul (6 + 6 * (k : ℝ)))).add (hi0.const_mul (1 + 7 * (k : ℝ)))
  have h_om_le : |∫ x in Omega1 k t β, remFn x| ≤
      (15 * C4 + 20 * C3 + 15 * C2 + (6 + 6 * (k : ℝ)) * C1 + (1 + 7 * (k : ℝ)) * C0) *
        deltaBeta β ^ 2 := by
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) h_dom_int
        (ae_of_all _ hpt)).trans ?_)
    rw [setIntegral_add5 (hi4.const_mul 15) (hi3.const_mul 20) (hi2'.const_mul 15)
        (hi1.const_mul (6 + 6 * (k : ℝ))) (hi0.const_mul (1 + 7 * (k : ℝ))),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have b4 := hPV4 hβ ht; have b3 := hPV3 hβ ht; have b2 := hPV2 hβ ht
    have b1 := hPV1 hβ ht; have b0 := hPV0 hβ ht
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  calc (k : ℝ) * |∫ x in Omega1 k t β, remFn x|
      ≤ (k : ℝ) * ((15 * C4 + 20 * C3 + 15 * C2 + (6 + 6 * (k : ℝ)) * C1 +
          (1 + 7 * (k : ℝ)) * C0) * deltaBeta β ^ 2) :=
        mul_le_mul_of_nonneg_left h_om_le (Nat.cast_nonneg k)
    _ ≤ (C_tot + 1) * deltaBeta β ^ 2 := by
        dsimp only [C_tot]; nlinarith [sq_nonneg (deltaBeta β)]

/-- Sharp `I₁` self-interaction expansion (`\ref{P.reduction3}`, L1704–1717):
`∫_{ℝ³} (V⁵ - ∑_j U_{t,j}⁵) Z_{k,t} dx = \tilde{\mathtt{c}}_1 t δ_β + O(δ_β²)` uniformly on
`t ∈ [a, b]`. -/
theorem integral_V_pow_five_sub_sum_mul_Zkt_sub_le (k : ℕ) (hk : 2 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      |(∫ x, (V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) -
        tildeC1Const k * t * deltaBeta β| ≤ C * deltaBeta β ^ 2 := by
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  let r₀ : ℝ := (2 * (k : ℝ))⁻¹
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le_half : r₀ ≤ 1 / 2 := by
    dsimp only [r₀]; rw [← one_div]
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    exact one_div_le_one_div_of_le two_pos (by linarith)
  obtain ⟨β₀, hβ₀_lt, hβ₀⟩ := exists_beta_small_eps hk hb
  obtain ⟨C0, hC0, hPV0⟩ := pv_omega1_six_le k hk (m := 0) (by omega) ha hab
  obtain ⟨C1, hC1, hPV1⟩ := pv_omega1_six_le k hk (m := 1) (by omega) ha hab
  obtain ⟨C2, hC2, hPV2⟩ := pv_omega1_six_le k hk (m := 2) (by omega) ha hab
  obtain ⟨C3, hC3, hPV3⟩ := pv_omega1_six_le k hk (m := 3) (by omega) ha hab
  obtain ⟨C4, hC4, hPV4⟩ := pv_omega1_six_le k hk (m := 4) (by omega) ha hab
  let WZ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 5 * U y ^ 4 * Z0 y
  have hZ0_meas : Measurable Z0 := by
    have : Z0 = fun x : EuclideanSpace ℝ (Fin 3) ↦
        (3 : ℝ) ^ (1 / 4 : ℝ) * (‖x‖ ^ 2 - 1) / (2 * (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ)) :=
      funext Z0_def
    rw [this]
    exact (measurable_const.mul ((measurable_id.norm.pow_const 2).sub measurable_const)).div
      (measurable_const.mul
        ((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const _))
  have hWZ_meas : Measurable WZ :=
    ((measurable_const.mul ((contDiff_U.continuous.measurable).pow_const 4)).mul hZ0_meas)
  have hWZ_bd : ∀ y, |WZ y| ≤ (5 * (3 : ℝ) ^ (5 / 4 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) :=
    fun y ↦ by
      dsimp only [WZ]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (pow_pos (U_pos y) 4)]
      have hZ : |Z0 y| ≤ U y := (abs_Z0_le_half_U y).trans (by linarith [U_nonneg y])
      have hU5 : U y ^ 4 * U y = (3 : ℝ) ^ (5 / 4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
        rw [show U y ^ 4 * U y = U y ^ 5 by ring, U_def, mul_pow,
          ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 5, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ))) 5,
          ← Real.rpow_mul (by positivity)]; norm_num
      calc 5 * U y ^ 4 * |Z0 y| ≤ 5 * U y ^ 4 * U y := by gcongr
        _ = (5 * (3 : ℝ) ^ (5 / 4 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
            linear_combination 5 * hU5
  obtain ⟨K_in, hKin, hin⟩ := integral_ball_rescaled_bubble_sub_le hWZ_meas (by positivity) hWZ_bd
  obtain ⟨K_c, hKc, hcompl⟩ :=
    integral_compl_rescaled_bubble_abs_le hWZ_meas (by positivity) hWZ_bd
  let C_rem : ℝ := 15 * C4 + 20 * C3 + 15 * C2 + (6 + (k : ℝ)) * C1 + (1 + (k : ℝ)) * C0
  let C_pair : ℝ := (K_in + K_c) / r₀ ^ 2 * b ^ 2 + 2 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3
  refine ⟨β₀, hβ₀_lt, (k : ℝ) * C_rem + (k : ℝ) ^ 2 * C_pair + 1,
    by dsimp only [C_rem, C_pair]; positivity, fun {β} hβ_le {t} ht ↦ ?_⟩
  obtain ⟨hβ, hbδ⟩ := hβ₀ hβ_le
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ0 : 0 < deltaBeta β := deltaBeta_pos hβ
  let ε : ℝ := t * deltaBeta β
  have hε_pos : 0 < ε := mul_pos ht0 hδ0
  have hε_r₀ : ε ≤ r₀ := (mul_le_mul_of_nonneg_right ht.2 hδ0.le).trans hbδ
  have htδ_half : |t * deltaBeta β| ≤ 1 / 2 := by
    rw [abs_of_pos hε_pos]; exact hε_r₀.trans hr₀_le_half
  have htδ_lt1 : t * deltaBeta β < 1 := by linarith [hε_r₀.trans hr₀_le_half]
  obtain ⟨hsep, hball_sub⟩ := sep_and_ball_subset_Omega1 hk htδ_half
  have h_mem6_U : ∀ j : Fin k, MemLp (Utj k t β j) 6 volume := fun j ↦ by
    have : Utj k t β j = bubble ε (xi k t β j) := funext (Utj_def k t β j)
    rw [this]; exact memLp_bubble hε_pos _
  have h_mem6_V : MemLp (V k t β) 6 volume := memLp_V ht0 hβ
  have h_mem6_Z : MemLp (Zkt k t β) 6 volume := memLp_Zkt ht0 hβ
  let I1Fn : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x
  have h_int_I1 : Integrable I1Fn volume := by
    have hV5Z : Integrable (fun x ↦ V k t β x ^ 5 * Zkt k t β x) volume :=
      (integrable_six_L6 h_mem6_V h_mem6_V h_mem6_V h_mem6_V h_mem6_V h_mem6_Z).congr
        (ae_of_all _ fun x ↦ by dsimp only; ring)
    have hU5Z : Integrable (fun x ↦ (∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) volume := by
      have : (fun x ↦ (∑ j : Fin k, Utj k t β j x ^ 5) * Zkt k t β x) =
          fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 5 * Zkt k t β x :=
        funext fun x ↦ Finset.sum_mul _ _ _
      rw [this]
      exact integrable_finset_sum_fn _ fun j _ ↦
        (integrable_six_L6 (h_mem6_U j) (h_mem6_U j) (h_mem6_U j)
          (h_mem6_U j) (h_mem6_U j) h_mem6_Z).congr (ae_of_all _ fun x ↦ by dsimp only; ring)
    exact (hV5Z.sub hU5Z).congr (ae_of_all _ fun x ↦ by dsimp only [I1Fn, Pi.sub_apply]; ring)
  have h_symm_I1 : ∀ x, I1Fn (rot (2 * Real.pi / k) x) = I1Fn x := fun x ↦ by
    dsimp only [I1Fn]
    have h_u5 : (∑ j : Fin k, Utj k t β j (rot (2 * Real.pi / k) x) ^ 5) =
        ∑ j : Fin k, Utj k t β j x ^ 5 := by
      have h := sum_Utj_rpow_rot_eq (k := k) (by omega) t β 5 x
      simpa only [Real.rpow_ofNat] using h
    rw [V_rot_eq (k := k) (by omega), h_u5, Zkt_rot_eq (k := k) (by omega)]
  change |(∫ x, I1Fn x) - tildeC1Const k * t * deltaBeta β| ≤ _
  rw [integral_rot_symm_eq_mul_Omega1_of_integrable hk ht0 hβ htδ_lt1 h_int_I1
    (ae_of_all _ h_symm_I1)]
  let leadFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    5 * Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) * Z0tj k t β 0 x
  have h_int_lead : Integrable leadFn volume := by
    have heq : leadFn = fun x ↦ ∑ j ∈ Finset.univ.erase (0 : Fin k),
        ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x := by
      ext x; dsimp only [leadFn, WZ, ε]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Utj_def, Utj_def, Z0tj_def, bubble_def, Z0Bubble_def, mul_pow,
        ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 4, ← Real.rpow_mul hε_pos.le,
        show ε ^ (-(5 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ) * (4 : ℕ)) * ε ^ (-(1 / 2 : ℝ)) by
          rw [← Real.rpow_add hε_pos]; norm_num]
      ring
    rw [heq]
    exact integrable_finset_sum_fn _ fun j hj ↦
      (hcompl hε_pos hr₀_pos hε_r₀ (hsep j (Finset.mem_erase.mp hj).1)).1
  have h_rem_om : |∫ x in Omega1 k t β, (I1Fn x - leadFn x)| ≤ C_rem * deltaBeta β ^ 2 := by
    have hpt : ∀ x, |I1Fn x - leadFn x| ≤
        15 * (Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 2) +
        20 * (Utj k t β 0 x ^ 3 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 3) +
        15 * (Utj k t β 0 x ^ 2 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 4) +
        (6 + (k : ℝ)) * (Utj k t β 0 x ^ 1 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 5) +
        (1 + (k : ℝ)) * (Utj k t β 0 x ^ 0 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 6) :=
      fun x ↦ by
        let A := Utj k t β 0 x
        let S := ∑ j ∈ Finset.univ.erase 0, Utj k t β j x
        let Z_0 := Z0tj k t β 0 x
        let Z_S := ∑ j ∈ Finset.univ.erase 0, Z0tj k t β j x
        have hA : 0 ≤ A := Utj_nonneg ht0.le hβ 0 x
        have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
        have hZ_j : ∀ j : Fin k, |Z0tj k t β j x| ≤ Utj k t β j x := fun j ↦ by
          rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_bubble hε_pos.le _ _
        have hZ0 : |Z_0| ≤ A := hZ_j 0
        have hZS : |Z_S| ≤ S :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hZ_j j)
        have h_le_S : ∀ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ≤ S := fun j hj ↦
          Finset.single_le_sum (fun i _ ↦ Utj_nonneg ht0.le hβ i x) hj
        have hU5_tail : (∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 5) ≤ (k : ℝ) * S ^ 5 := by
          refine (Finset.sum_le_sum fun j hj ↦
            pow_le_pow_left₀ (Utj_nonneg ht0.le hβ j x) (h_le_S j hj) 5).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
            (pow_nonneg hS 5)
        have hU5_nn : 0 ≤ ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 5 :=
          Finset.sum_nonneg fun j _ ↦ pow_nonneg (Utj_nonneg ht0.le hβ j x) 5
        let R5 := (10 * A ^ 3 * S ^ 2 + 10 * A ^ 2 * S ^ 3 + 5 * A * S ^ 4 + S ^ 5) -
          ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 5
        have hR5_abs : |R5| ≤
            10 * A ^ 3 * S ^ 2 + 10 * A ^ 2 * S ^ 3 + 5 * A * S ^ 4 + (1 + (k : ℝ)) * S ^ 5 := by
          rw [abs_le]
          have : 0 ≤ 10 * A ^ 3 * S ^ 2 + 10 * A ^ 2 * S ^ 3 + 5 * A * S ^ 4 := by positivity
          have : 0 ≤ (k : ℝ) * S ^ 5 := by positivity
          have : 0 ≤ S ^ 5 := by positivity
          dsimp only [R5]; constructor <;> linarith
        have h_id : I1Fn x - leadFn x = 5 * A ^ 4 * S * Z_S + R5 * (Z_0 + Z_S) := by
          dsimp only [I1Fn, leadFn, R5]
          have hV : V k t β x = A + S := V_eq_Utj_zero_add_sum t β x
          have hZ : Zkt k t β x = Z_0 + Z_S := by
            rw [Zkt_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
          have hU5 : (∑ j : Fin k, Utj k t β j x ^ 5) =
              A ^ 5 + ∑ j ∈ Finset.univ.erase 0, Utj k t β j x ^ 5 :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
          rw [hV, hZ, hU5]; ring
        rw [h_id]
        have hZ_sum : |Z_0 + Z_S| ≤ A + S :=
          (abs_add_le Z_0 Z_S).trans (add_le_add hZ0 hZS)
        calc |5 * A ^ 4 * S * Z_S + R5 * (Z_0 + Z_S)|
            ≤ |5 * A ^ 4 * S * Z_S| + |R5 * (Z_0 + Z_S)| := abs_add_le _ _
          _ = 5 * A ^ 4 * S * |Z_S| + |R5| * |Z_0 + Z_S| := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 5 * A ^ 4 * S), abs_mul]
          _ ≤ 5 * A ^ 4 * S * S +
                (10 * A ^ 3 * S ^ 2 + 10 * A ^ 2 * S ^ 3 + 5 * A * S ^ 4 +
                  (1 + (k : ℝ)) * S ^ 5) * (A + S) :=
              add_le_add (mul_le_mul_of_nonneg_left hZS (by positivity))
                (mul_le_mul hR5_abs hZ_sum (abs_nonneg _) (by positivity))
          _ = 15 * (A ^ 4 * S ^ 2) + 20 * (A ^ 3 * S ^ 3) + 15 * (A ^ 2 * S ^ 4) +
                (6 + (k : ℝ)) * (A ^ 1 * S ^ 5) + (1 + (k : ℝ)) * (A ^ 0 * S ^ 6) := by ring
    have hi_pv (m : ℕ) (hm : m ≤ 4) : IntegrableOn
        (fun x ↦ Utj k t β 0 x ^ m * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 - m))
        (Omega1 k t β) volume := by
      have h0 := integrableOn_Omega1_PremoselliVetois hk (ν := (m : ℝ)) (γ := ((6 - m : ℕ) : ℝ))
        (Nat.cast_nonneg m) (Nat.cast_nonneg _)
        (by rw [Nat.cast_sub (by omega : m ≤ 6)]; push_cast; linarith) ht0 hβ
      exact h0.congr_fun (fun x _ ↦ by
        dsimp only
        rw [show 6 - (m : ℝ) - ((6 - m : ℕ) : ℝ) = 0 by
          rw [Nat.cast_sub (by omega : m ≤ 6)]; push_cast; ring,
          Real.rpow_zero, one_mul, Real.rpow_natCast, Real.rpow_natCast])
        (measurableSet_Omega1 k t β)
    have hi4 := hi_pv 4 (by omega); have hi3 := hi_pv 3 (by omega)
    have hi2' := hi_pv 2 (by omega); have hi1 := hi_pv 1 (by omega)
    have hi0 := hi_pv 0 (by omega)
    have h_dom : IntegrableOn (fun x ↦
        15 * (Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 2) +
        20 * (Utj k t β 0 x ^ 3 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 3) +
        15 * (Utj k t β 0 x ^ 2 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 4) +
        (6 + (k : ℝ)) * (Utj k t β 0 x ^ 1 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 5) +
        (1 + (k : ℝ)) * (Utj k t β 0 x ^ 0 * (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ 6))
        (Omega1 k t β) volume :=
      ((((hi4.const_mul 15).add (hi3.const_mul 20)).add (hi2'.const_mul 15)).add
        (hi1.const_mul (6 + (k : ℝ)))).add (hi0.const_mul (1 + (k : ℝ)))
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) h_dom
        (ae_of_all _ hpt)).trans ?_)
    rw [setIntegral_add5 (hi4.const_mul 15) (hi3.const_mul 20) (hi2'.const_mul 15)
        (hi1.const_mul (6 + (k : ℝ))) (hi0.const_mul (1 + (k : ℝ))),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have b4 := hPV4 hβ ht; have b3 := hPV3 hβ ht; have b2 := hPV2 hβ ht
    have b1 := hPV1 hβ ht; have b0 := hPV0 hβ ht
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    dsimp only [C_rem]; nlinarith
  have h3_mul : (3 : ℝ) ^ (1 / 4 : ℝ) * (2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.pi) =
      2 * Real.sqrt 3 * Real.pi := by
    have : (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 := by
      rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num
    linear_combination 2 * Real.pi * this
  have h_int_WZ : ∫ y, WZ y = 2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.pi := by
    have hwz : (∫ y, WZ y) = 5 * ∫ y, U y ^ 4 * Z0 y := by
      dsimp only [WZ]; simp_rw [mul_assoc]; exact integral_const_mul 5 _
    exact hwz.trans five_mul_integral_U_pow_four_mul_Z0
  have h_lead_om :
      |(k : ℝ) * (∫ x in Omega1 k t β, leadFn x) - tildeC1Const k * t * deltaBeta β| ≤
        (k : ℝ) ^ 2 * C_pair * deltaBeta β ^ 2 := by
    have h_sum_lead : ∫ x in Omega1 k t β, leadFn x =
        ∑ j ∈ Finset.univ.erase (0 : Fin k), ∫ x in Omega1 k t β,
          ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x := by
      have heq : leadFn = fun x ↦ ∑ j ∈ Finset.univ.erase (0 : Fin k),
          ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x := by
        ext x; dsimp only [leadFn, WZ, ε]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Utj_def, Utj_def, Z0tj_def, bubble_def, Z0Bubble_def, mul_pow,
          ← Real.rpow_natCast (ε ^ (-(1 / 2 : ℝ))) 4, ← Real.rpow_mul hε_pos.le,
          show ε ^ (-(5 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ) * (4 : ℕ)) * ε ^ (-(1 / 2 : ℝ)) by
            rw [← Real.rpow_add hε_pos]; norm_num]
        ring
      rw [heq, integral_finset_sum_fn _ fun j hj ↦
        (hcompl hε_pos hr₀_pos hε_r₀ (hsep j (Finset.mem_erase.mp hj).1)).1.integrableOn]
    have h_each_j : ∀ j ∈ Finset.univ.erase (0 : Fin k),
        |(∫ x in Omega1 k t β,
            ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x) -
          2 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
            (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))| ≤
          C_pair * deltaBeta β ^ 2 := fun j hj ↦ by
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      obtain ⟨hint_j, hbd_cj⟩ := hcompl hε_pos hr₀_pos hε_r₀ (hsep j hj0)
      have h_om_split : Omega1 k t β =
          ball (xi k t β 0) r₀ ∪ (Omega1 k t β \ ball (xi k t β 0) r₀) :=
        (Set.union_sdiff_cancel hball_sub).symm
      rw [h_om_split, setIntegral_union disjoint_sdiff_self_right
        ((measurableSet_Omega1 k t β).diff measurableSet_ball)
        hint_j.integrableOn hint_j.integrableOn]
      have h_in_j := hin hε_pos hr₀_pos hε_r₀ (hr₀_le_half.trans (by norm_num)) (hsep j hj0)
      rw [h_int_WZ, show ε * (3 : ℝ) ^ (1 / 4 : ℝ) / ‖xi k t β 0 - xi k t β j‖ *
            (2 * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.pi) =
          2 * Real.sqrt 3 * Real.pi * ε * ‖xi k t β 0 - xi k t β j‖⁻¹ by
          rw [div_eq_mul_inv]; linear_combination ε * ‖xi k t β 0 - xi k t β j‖⁻¹ * h3_mul]
        at h_in_j
      have h_diff_j : |∫ x in Omega1 k t β \ ball (xi k t β 0) r₀,
          ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x| ≤
          (K_c / r₀ ^ 2) * ε ^ 2 := by
        refine abs_integral_le_integral_abs.trans ?_
        have heq_abs : (fun x ↦
            |ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x|) =
            fun x ↦ |ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0))| *
              bubble ε (xi k t β j) x :=
          funext fun x ↦ by rw [abs_mul, abs_of_nonneg (bubble_nonneg hε_pos.le _ _)]
        rw [heq_abs]
        have hint_abs : IntegrableOn
            (fun x ↦ |ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0))| *
              bubble ε (xi k t β j) x) ((ball (xi k t β 0) r₀)ᶜ) volume := by
          simpa only [← heq_abs] using hint_j.abs.integrableOn
        have hsub_c : Omega1 k t β \ ball (xi k t β 0) r₀ ⊆ (ball (xi k t β 0) r₀)ᶜ :=
          fun _ hx ↦ hx.2
        exact (setIntegral_mono_set hint_abs
          (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (bubble_nonneg hε_pos.le _ _))
          hsub_c.eventuallySubset).trans hbd_cj
      have h_inv := inv_norm_xi_zero_sub_sub_le hk htδ_half hj0
      have h_eps_le : ε ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right ht.2 hδ0.le
      have h_eps2 : ε ^ 2 ≤ b ^ 2 * deltaBeta β ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hε_pos.le h_eps_le 2
      have h_eps3 : ε * (t * deltaBeta β) ^ 2 ≤ b ^ 3 * deltaBeta β ^ 3 := by
        have h_eq3 : ε * (t * deltaBeta β) ^ 2 = ε ^ 3 := by dsimp only [ε]; ring
        rw [h_eq3, ← mul_pow]; exact pow_le_pow_left₀ hε_pos.le h_eps_le 3
      have hδ3_le : deltaBeta β ^ 3 ≤ deltaBeta β ^ 2 := by
        have hδ1 : deltaBeta β ≤ 1 :=
          (deltaBeta_lt_exp_neg_two hβ).le.trans (Real.exp_le_one_iff.mpr (by norm_num))
        nlinarith [sq_nonneg (deltaBeta β)]
      have h_2 : |2 * Real.sqrt 3 * Real.pi * ε * ‖xi k t β 0 - xi k t β j‖⁻¹ -
          2 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
            (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))| ≤
          2 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 := by
        rw [show 2 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
              (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) =
            2 * Real.sqrt 3 * Real.pi * ε *
              ((Real.sqrt 2)⁻¹ *
                (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))) by ring,
          ← mul_sub, abs_mul, abs_of_pos (by positivity)]
        calc 2 * Real.sqrt 3 * Real.pi * ε *
                |‖xi k t β 0 - xi k t β j‖⁻¹ -
                  (Real.sqrt 2)⁻¹ *
                    (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))|
            ≤ 2 * Real.sqrt 3 * Real.pi * ε * ((k : ℝ) * (t * deltaBeta β) ^ 2) :=
              mul_le_mul_of_nonneg_left h_inv (by positivity)
          _ = 2 * Real.sqrt 3 * Real.pi * (k : ℝ) * (ε * (t * deltaBeta β) ^ 2) := by ring
          _ ≤ 2 * Real.sqrt 3 * Real.pi * (k : ℝ) * (b ^ 3 * deltaBeta β ^ 3) :=
              mul_le_mul_of_nonneg_left h_eps3 (by positivity)
          _ ≤ 2 * Real.sqrt 3 * Real.pi * (k : ℝ) * (b ^ 3 * deltaBeta β ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hδ3_le (by positivity)) (by positivity)
          _ = 2 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 := by ring
      let B_in := ∫ x in ball (xi k t β 0) r₀,
        ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x
      let B_out := ∫ x in Omega1 k t β \ ball (xi k t β 0) r₀,
        ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x
      let T1 := 2 * Real.sqrt 3 * Real.pi * ε * ‖xi k t β 0 - xi k t β j‖⁻¹
      let T2 := 2 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
        (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ))
      change |(B_in + B_out) - T2| ≤ C_pair * deltaBeta β ^ 2
      have h_tr : |(B_in + B_out) - T2| ≤ |B_in - T1| + |B_out| + |T1 - T2| := by
        rw [show (B_in + B_out) - T2 = (B_in - T1) + B_out + (T1 - T2) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      refine h_tr.trans ?_
      calc |B_in - T1| + |B_out| + |T1 - T2|
          ≤ (K_in / r₀ ^ 2) * ε ^ 2 + (K_c / r₀ ^ 2) * ε ^ 2 +
              2 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 :=
            add_le_add (add_le_add h_in_j h_diff_j) h_2
        _ = ((K_in + K_c) / r₀ ^ 2) * ε ^ 2 +
              2 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 := by ring
        _ ≤ ((K_in + K_c) / r₀ ^ 2) * (b ^ 2 * deltaBeta β ^ 2) +
              2 * Real.sqrt 3 * Real.pi * (k : ℝ) * b ^ 3 * deltaBeta β ^ 2 := by gcongr
        _ = C_pair * deltaBeta β ^ 2 := by dsimp only [C_pair]; ring
    have hc1_rew : tildeC1Const k * t * deltaBeta β =
        (k : ℝ) * ∑ j ∈ Finset.univ.erase (0 : Fin k),
          2 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
            (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)) := by
      have hs6 : 2 * Real.sqrt 3 * (Real.sqrt 2)⁻¹ = Real.sqrt 6 :=
        calc 2 * Real.sqrt 3 * (Real.sqrt 2)⁻¹
            = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 3 * (Real.sqrt 2)⁻¹ := by
                rw [Real.mul_self_sqrt two_pos.le]
          _ = Real.sqrt 2 * Real.sqrt 3 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
          _ = Real.sqrt 6 := by
                rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', mul_one,
                  ← Real.sqrt_mul two_pos.le]
                norm_num
      rw [tildeC1Const_eq_c1Const, c1Const_eq_sum_erase_zero, ← hs6]
      dsimp only [ε]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h_sum_lead, hc1_rew, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg k)]
    have hsum_bd : |∑ j ∈ Finset.univ.erase (0 : Fin k),
          ((∫ x in Omega1 k t β,
              ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x) -
            2 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
              (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)))| ≤
        (k : ℝ) * (C_pair * deltaBeta β ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j hj ↦ h_each_j j hj).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [C_pair]; positivity)
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    calc (k : ℝ) * |∑ j ∈ Finset.univ.erase (0 : Fin k),
            ((∫ x in Omega1 k t β,
                ε ^ (-(5 / 2 : ℝ)) * WZ (ε⁻¹ • (x - xi k t β 0)) * bubble ε (xi k t β j) x) -
              2 * Real.sqrt 3 * Real.pi * ε * (Real.sqrt 2)⁻¹ *
                (1 - Real.cos (2 * Real.pi * (j : ℕ) / (k : ℝ))) ^ (-(1 / 2 : ℝ)))|
        ≤ (k : ℝ) * ((k : ℝ) * (C_pair * deltaBeta β ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg k)
      _ = (k : ℝ) ^ 2 * C_pair * deltaBeta β ^ 2 := by ring
  have h_split_om : ∫ x in Omega1 k t β, I1Fn x =
      (∫ x in Omega1 k t β, (I1Fn x - leadFn x)) + ∫ x in Omega1 k t β, leadFn x := by
    have h_sub_on : IntegrableOn (fun x ↦ I1Fn x - leadFn x) (Omega1 k t β) volume :=
      (h_int_I1.sub h_int_lead).integrableOn
    rw [← integral_add h_sub_on h_int_lead.integrableOn]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  rw [h_split_om, mul_add,
    show (k : ℝ) * (∫ x in Omega1 k t β, (I1Fn x - leadFn x)) +
        (k : ℝ) * (∫ x in Omega1 k t β, leadFn x) - tildeC1Const k * t * deltaBeta β =
      (k : ℝ) * (∫ x in Omega1 k t β, (I1Fn x - leadFn x)) +
        ((k : ℝ) * (∫ x in Omega1 k t β, leadFn x) - tildeC1Const k * t * deltaBeta β) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have h1 := mul_le_mul_of_nonneg_left h_rem_om (Nat.cast_nonneg k)
  calc (k : ℝ) * |∫ x in Omega1 k t β, (I1Fn x - leadFn x)| +
          |(k : ℝ) * (∫ x in Omega1 k t β, leadFn x) - tildeC1Const k * t * deltaBeta β|
      ≤ (k : ℝ) * (C_rem * deltaBeta β ^ 2) + (k : ℝ) ^ 2 * C_pair * deltaBeta β ^ 2 :=
        add_le_add h1 h_lead_om
    _ ≤ ((k : ℝ) * C_rem + (k : ℝ) ^ 2 * C_pair + 1) * deltaBeta β ^ 2 := by
        nlinarith [sq_nonneg (deltaBeta β)]

end Papers.arxiv_2411_07951
