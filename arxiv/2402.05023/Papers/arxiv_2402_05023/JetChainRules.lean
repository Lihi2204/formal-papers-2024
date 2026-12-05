module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.FlatnessLinearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Jet Space Chain Rules and Flatness Prolongation Induction

Chain rules, restriction congruence, equilibrium vanishing, and inductive flatness inverse
criteria.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology MultiIndex AdjointSensitivity
open Function (uncurry)
open scoped ContDiff Matrix

/-! ### 1. Total Derivative Chain Rules and Restriction Congruence -/

/-- Jet restriction `jetRestrict hA hB` bundled as a continuous linear map. -/
@[expose] noncomputable def jetRestrictCLM {m : ℕ} {A' A B B' : MultiIndex m} (hA : A' ≤ A)
    (hB : B ≤ B') : JetSpace A' B' →L[ℝ] JetSpace A B where
  toFun := jetRestrict hA hB; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := (contDiff_jetRestrict hA hB).continuous
lemma jetRestrictCLM_def {m : ℕ} {A' A B B' : MultiIndex m} (hA : A' ≤ A) (hB : B ≤ B') :
    ⇑(jetRestrictCLM hA hB) = jetRestrict hA hB := rfl
@[simp, grind =] lemma jetRestrictCLM_apply {m : ℕ} {A' A B B' : MultiIndex m} (hA : A' ≤ A)
    (hB : B ≤ B') (Y : JetSpace A' B') : jetRestrictCLM hA hB Y = jetRestrict hA hB Y := rfl

/-- Shifted velocity vector `idx ↦ Y (j, α + 1)` paired with `coordJacobian`. -/
@[expose] def jetStepVec {m : ℕ} (B : MultiIndex m) (Y : JetSpace 0 (B + const m 1)) :
    JetSpace 0 B := fun idx ↦ Y ⟨idx.1, ⟨idx.2.1 + 1, Int.natCast_nonneg _, by
  have := idx.2.2.2; simp only [Pi.add_apply, const_apply]; omega⟩⟩
lemma jetStepVec_def {m : ℕ} (B : MultiIndex m) (Y : JetSpace 0 (B + const m 1)) :
    jetStepVec B Y = fun idx ↦ Y ⟨idx.1, ⟨idx.2.1 + 1, Int.natCast_nonneg _, by
      have := idx.2.2.2; simp only [Pi.add_apply, const_apply]; omega⟩⟩ := rfl
@[simp, grind =] lemma jetStepVec_apply {m : ℕ} (B : MultiIndex m)
    (Y : JetSpace 0 (B + const m 1)) (idx : JetIdx 0 B) : jetStepVec B Y idx = Y ⟨idx.1,
      ⟨idx.2.1 + 1, Int.natCast_nonneg _, by
        have := idx.2.2.2; simp only [Pi.add_apply, const_apply]; omega⟩⟩ := rfl

/-- Componentwise identification of `jetTotalDeriv F Y i` with directional `fderiv`. -/
theorem jetTotalDeriv_apply_eq_fderiv {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + const m 1)) (i : ι) :
    jetTotalDeriv F Y i = fderiv ℝ (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_const B
      one_pos.le) Y) (jetStepVec B Y) := by
  rw [jetTotalDeriv_def, Matrix.mulVec, dotProduct]; by_cases hD : DifferentiableAt ℝ
      (fun Z ↦ F Z i) (jetRestrict le_rfl (le_add_const B one_pos.le) Y)
  · change ∑ idx : JetIdx 0 B, coordJacobian F _ i idx * jetStepVec B Y idx = _
    simp_rw [coordJacobian_apply, mul_comm _ (jetStepVec B Y _), ← smul_eq_mul, ← map_smul,
      ← map_sum]; congr 1; exact (pi_eq_sum_univ' _).symm
  · simp_rw [coordJacobian_apply, fderiv_zero_of_not_differentiableAt hD, zero_apply, zero_mul,
      Finset.sum_const_zero]

/-- Fréchet derivative representation of `jetTotalDeriv F Y` when `F` is differentiable. -/
theorem jetTotalDeriv_eq_fderiv {m : ℕ} {ι : Type*} [Finite ι] {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + const m 1)}
    (hF : DifferentiableAt ℝ F (jetRestrict le_rfl (le_add_const B one_pos.le) Y)) :
    jetTotalDeriv F Y = fderiv ℝ F (jetRestrict le_rfl (le_add_const B one_pos.le) Y)
      (jetStepVec B Y) := by
  cases nonempty_fintype ι; rw [jetTotalDeriv_def, coordJacobian_mulVec hF]; rfl

/-- Total derivative commutes with jet restriction under local agreement. -/
theorem jetTotalDeriv_comp_restrict {m : ℕ} {ι : Type*} [Finite ι] {B₁ B₂ : MultiIndex m}
    (h₁₂ : B₂ ≤ B₁) (hstep : B₂ + const m 1 ≤ B₁ + const m 1) {F₁ : JetSpace 0 B₁ → (ι → ℝ)}
    {F : JetSpace 0 B₂ → (ι → ℝ)} {Y : JetSpace 0 (B₁ + const m 1)}
    (hF : DifferentiableAt ℝ F (jetRestrict le_rfl (le_add_const B₂ one_pos.le)
      (jetRestrict le_rfl hstep Y))) (hcongr : F₁ =ᶠ[𝓝 (jetRestrict le_rfl (le_add_const B₁
      one_pos.le) Y)] fun Z ↦ F (jetRestrict le_rfl h₁₂ Z)) :
    jetTotalDeriv F₁ Y = jetTotalDeriv F (jetRestrict le_rfl hstep Y) := by
  let π := jetRestrictCLM (m := m) (A' := 0) (A := 0) le_rfl h₁₂
  let Z := jetRestrict le_rfl (le_add_const B₁ one_pos.le) Y
  rw [jetTotalDeriv_congr hcongr]; change jetTotalDeriv (F ∘ π) Y = _
  rw [jetTotalDeriv_eq_fderiv (hF.comp Z π.differentiableAt), fderiv_comp Z hF π.differentiableAt,
    ContinuousLinearMap.comp_apply, π.fderiv, jetTotalDeriv_eq_fderiv hF]; rfl

/-- Chain rule for `jetTotalDeriv (fun Z ↦ g (A Z)) Y` via `coordJacobian`. -/
theorem jetTotalDeriv_comp_state {m : ℕ} {ξ ι : Type*} [Fintype ξ] [DecidableEq ξ] [Finite ι]
    {B : MultiIndex m} {A : JetSpace 0 B → (ξ → ℝ)} {g : (ξ → ℝ) → (ι → ℝ)} {Y : JetSpace 0 (B +
    const m 1)} (hA : DifferentiableAt ℝ A (jetRestrict le_rfl (le_add_const B one_pos.le) Y))
    (hg : DifferentiableAt ℝ g (A (jetRestrict le_rfl (le_add_const B one_pos.le) Y))) :
    jetTotalDeriv (fun Z ↦ g (A Z)) Y = coordJacobian g (A (jetRestrict le_rfl (le_add_const B
      one_pos.le) Y)) *ᵥ jetTotalDeriv A Y := by
  cases nonempty_fintype ι; change jetTotalDeriv (g ∘ A) Y = _
  rw [jetTotalDeriv_eq_fderiv (hg.comp _ hA), fderiv_comp _ hg hA,
    ContinuousLinearMap.comp_apply, ← jetTotalDeriv_eq_fderiv hA, coordJacobian_mulVec hg]

/-- General two-argument chain rule for `jetTotalDeriv (fun Z ↦ g (A Z) (C Z)) Y`. -/
theorem jetTotalDeriv_comp_general {m : ℕ} {ξ η ι : Type*} [Fintype ξ] [DecidableEq ξ]
    [Fintype η] [DecidableEq η] [Finite ι] {B : MultiIndex m} {A : JetSpace 0 B → (ξ → ℝ)}
    {C : JetSpace 0 B → (η → ℝ)} {g : (ξ → ℝ) → (η → ℝ) → (ι → ℝ)} {Y : JetSpace 0 (B +
    const m 1)} (hA : DifferentiableAt ℝ A (jetRestrict le_rfl (le_add_const B one_pos.le) Y))
    (hC : DifferentiableAt ℝ C (jetRestrict le_rfl (le_add_const B one_pos.le) Y))
    (hg : DifferentiableAt ℝ (uncurry g) (A (jetRestrict le_rfl (le_add_const B one_pos.le) Y),
      C (jetRestrict le_rfl (le_add_const B one_pos.le) Y))) :
    jetTotalDeriv (fun Z ↦ g (A Z) (C Z)) Y = partialJacX g (A (jetRestrict le_rfl
      (le_add_const B one_pos.le) Y)) (C (jetRestrict le_rfl (le_add_const B one_pos.le) Y)) *ᵥ
      jetTotalDeriv A Y + partialJacU g (A (jetRestrict le_rfl (le_add_const B one_pos.le) Y))
      (C (jetRestrict le_rfl (le_add_const B one_pos.le) Y)) *ᵥ jetTotalDeriv C Y := by
  cases nonempty_fintype ι
  have hc := hg.hasFDerivAt.comp (g := uncurry g) (f := fun Z ↦ (A Z, C Z)) _
    (hA.hasFDerivAt.prodMk hC.hasFDerivAt)
  change jetTotalDeriv (uncurry g ∘ fun Z ↦ (A Z, C Z)) Y = _
  rw [jetTotalDeriv_eq_fderiv hc.differentiableAt, hc.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ← jetTotalDeriv_eq_fderiv hA, ← jetTotalDeriv_eq_fderiv hC,
    fderiv_uncurry_vec hg]

/-- Total derivative of a coordinate slice shifts order `k` to `k + 1`. -/
theorem jetTotalDeriv_coord {m : ℕ} {B : MultiIndex m} {k : ℕ} (hk : ∀ j : Fin m, (k : ℤ) ≤ B j)
    (Y : JetSpace 0 (B + const m 1)) :
    jetTotalDeriv (fun Z : JetSpace 0 B ↦ fun j : Fin m ↦ Z ⟨j, ⟨k, Nat.cast_nonneg k, hk j⟩⟩)
        Y = fun j : Fin m ↦ Y ⟨j, ⟨k + 1, Nat.cast_nonneg (k + 1), by
      have := hk j; simp only [Pi.add_apply, const_apply]; omega⟩⟩ := by
  let L : JetSpace 0 B →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.proj (R := ℝ) ⟨j, ⟨k, Nat.cast_nonneg k, hk j⟩⟩
  change jetTotalDeriv L Y = _; rw [jetTotalDeriv_eq_fderiv L.differentiableAt, L.fderiv]; rfl

/-- Local congruence for iterated total time derivatives `jetIterTotalDeriv k`. -/
theorem jetIterTotalDeriv_congr {m : ℕ} {ι : Type*} {B : MultiIndex m} (k : ℕ)
    {F₁ F₂ : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + const m (k : ℤ))}
    (h : F₁ =ᶠ[𝓝 (jetRestrict le_rfl (le_add_const B (Int.natCast_nonneg k)) Y)] F₂) :
    jetIterTotalDeriv k F₁ Y = jetIterTotalDeriv k F₂ Y := by
  induction k with | zero => exact h.self_of_nhds | succ k ih =>
    rw [jetIterTotalDeriv_succ, jetIterTotalDeriv_succ]; refine jetTotalDeriv_congr ?_
    filter_upwards [(contDiff_jetRestrict (A := 0) le_rfl (le_add_const B
      (Int.natCast_nonneg k))).continuous.continuousAt.tendsto.eventually
      (by rw [jetRestrict_comp]; exact h.eventually_nhds)] with _ hZ; exact ih hZ

/-- Iterated total derivative commutes with jet restriction on open domains of `C^∞` maps. -/
theorem jetIterTotalDeriv_congr_restrict {m : ℕ} {ι : Type*} [Fintype ι] {B₁ B₂ : MultiIndex m}
    (k : ℕ) (h₁₂ : B₂ ≤ B₁) {U : Set (JetSpace 0 B₂)} (hU : IsOpen U) {F₁ : JetSpace 0 B₁ →
    (ι → ℝ)} {F : JetSpace 0 B₂ → (ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hEq : ∀ Z : JetSpace 0 B₁,
      jetRestrict le_rfl h₁₂ Z ∈ U → F₁ Z = F (jetRestrict le_rfl h₁₂ Z))
    {Y : JetSpace 0 (B₁ + const m (k : ℤ))} (hY : jetRestrict le_rfl (h₁₂.trans (le_add_const B₁
      (Int.natCast_nonneg k))) Y ∈ U) : jetIterTotalDeriv k F₁ Y = jetIterTotalDeriv k F
      (jetRestrict le_rfl (add_le_add_left h₁₂ _) Y) := by
  induction k with | zero => exact hEq _ (by rw [jetRestrict_comp]; exact hY) | succ k ih =>
    rw [jetIterTotalDeriv_succ, jetIterTotalDeriv_succ, jetRestrict_comp]
    let W := jetRestrict le_rfl (add_const_add_one_le B₁ k) Y
    have hstep := add_le_add_left (add_le_add_left h₁₂ (const m (k : ℤ))) (const m 1)
    have hkd := (contDiffAt_jetIterTotalDeriv k (F := F) (Y₀ := jetRestrict le_rfl (le_add_const _
      one_pos.le) (jetRestrict le_rfl hstep W)) (by
        rw [jetRestrict_comp, jetRestrict_comp, jetRestrict_comp]
        exact hF.contDiffAt (hU.mem_nhds hY))).differentiableAt (by decide)
    refine (jetTotalDeriv_comp_restrict (add_le_add_left h₁₂ _) hstep hkd ?_).trans
      (by rw [jetRestrict_comp])
    filter_upwards [(hU.preimage (contDiff_jetRestrict (A := 0) le_rfl (h₁₂.trans
      (le_add_const B₁ (Int.natCast_nonneg k)))).continuous).mem_nhds
      (by simpa [W, jetRestrict_comp] using hY)] with _ hZ; exact ih hZ

/-! ### 2. Finite-Order Smoothness and Prolongation Derivative Formulas -/

private lemma coe_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
private noncomputable def prodRestrictNatCLM (n m : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    (Fin n → ℝ) × JetSpace 0 (const m (l₂ : ℤ)) →L[ℝ] (Fin n → ℝ) × JetSpace 0 (const m
      (l₁ : ℤ)) where
  toFun p := (p.1, jetRestrict le_rfl (const_nat_le h) p.2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_fst.prodMk ((contDiff_jetRestrict le_rfl (const_nat_le h)).continuous.comp
    continuous_snd)
private lemma prodRestrictNatCLM_apply (n m : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) (p) :
    prodRestrictNatCLM n m h p = (p.1, jetRestrict le_rfl (const_nat_le h) p.2) := rfl
private lemma eventually_contDiffAt_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} {n : ℕ∞ω} (r : ℕ)
    (hf : ContDiffAt ℝ n f x₀) (hr : (r : ℕ∞ω) ≤ n) : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (r : ℕ∞ω) f x :=
  let ⟨_, hu, hcd⟩ := hf.contDiffOn (m := (r : ℕ∞ω)) hr (by simp)
  (eventually_mem_nhds_iff.mpr hu).mono fun _ h ↦ hcd.contDiffAt h
private lemma eventually_diff_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x₀) (hn : (1 : ℕ∞ω) ≤ n) : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
  (eventually_contDiffAt_nat 1 hf hn).mono fun _ h ↦ h.differentiableAt (by decide)
private lemma eventually_comp_jetRestrict {m : ℕ} {A B B' : MultiIndex m} (hB : B ≤ B')
    {seq : ℕ → Fin m → ℝ} {P : JetSpace A B → Prop} (hP : ∀ᶠ Z in 𝓝 (jetOfSeq A B seq), P Z) :
    ∀ᶠ Y in 𝓝 (jetOfSeq A B' seq), P (jetRestrict le_rfl hB Y) :=
  (contDiff_jetRestrict le_rfl hB).continuous.continuousAt.tendsto.eventually
    (jetRestrict_jetOfSeq le_rfl hB seq ▸ hP)
private lemma eventually_prod_jetRestrict {m n : ℕ} {B₁ B₂ : MultiIndex m} (hB : B₁ ≤ B₂)
    {x₀ : Fin n → ℝ} {seq : ℕ → Fin m → ℝ} {P : (Fin n → ℝ) × JetSpace 0 B₁ → Prop}
    (hP : ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 B₁ seq), P p) :
    ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 B₂ seq), P (p.1, jetRestrict le_rfl hB p.2) :=
  (continuous_fst.prodMk ((contDiff_jetRestrict le_rfl hB).continuous.comp
    continuous_snd)).continuousAt.tendsto.eventually
    (show ∀ᶠ y in 𝓝 (x₀, jetRestrict le_rfl hB (jetOfSeq 0 B₂ seq)), P y from
      jetRestrict_jetOfSeq le_rfl hB seq ▸ hP)
private lemma continuousAt_comp_jetRestrict {m : ℕ} {B₁ B₂ : MultiIndex m} {Y : Type*}
    [TopologicalSpace Y] (hB : B₁ ≤ B₂) {seq : ℕ → Fin m → ℝ} {f : JetSpace 0 B₁ → Y}
    (hf : ContinuousAt f (jetOfSeq 0 B₁ seq)) :
    ContinuousAt (fun Z : JetSpace 0 B₂ ↦ f (jetRestrict le_rfl hB Z)) (jetOfSeq 0 B₂ seq) :=
  (jetRestrict_jetOfSeq le_rfl hB seq ▸ hf).comp
    (contDiff_jetRestrict le_rfl hB).continuous.continuousAt
private lemma contDiffAt_jetIterTotalDeriv_nat {m : ℕ} {ι : Type*} [Fintype ι] {B : MultiIndex m}
    {r : ℕ} (k : ℕ) {F : JetSpace 0 B → (ι → ℝ)} {Y₀ : JetSpace 0 (B + const m (k : ℤ))}
    (hF : ContDiffAt ℝ ((r + k : ℕ) : ℕ∞ω) F (jetRestrict le_rfl (le_add_const B
      (Int.natCast_nonneg k)) Y₀)) : ContDiffAt ℝ (r : ℕ∞ω) (jetIterTotalDeriv k F) Y₀ := by
  induction k generalizing r with
  | zero =>
    exact hF.comp Y₀
      (jetRestrictCLM (A := 0) le_rfl (le_add_const B le_rfl)).contDiff.contDiffAt
  | succ k ih =>
    let W₀ := jetRestrict le_rfl (add_const_add_one_le B k) Y₀
    let rB := jetRestrictCLM (A := 0) le_rfl (le_add_const (B + const m (k : ℤ)) one_pos.le)
    have hk : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) (jetIterTotalDeriv k F) (rB W₀) :=
      ih (hF.of_le (by exact_mod_cast (by omega : r + 1 + k ≤ r + (k + 1))))
    exact ((((hk.fderiv_right (by norm_cast)).comp W₀ rB.contDiff.contDiffAt).clm_apply
      ((contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _).contDiffAt : ContDiffAt ℝ (r :
        ℕ∞ω) (jetStepVec _) W₀)).congr_of_eventuallyEq <|
      (rB.continuous.continuousAt.tendsto.eventually (eventually_diff_of_contDiff hk (by
        exact_mod_cast Nat.succ_pos r))).mono fun _ hY ↦ jetTotalDeriv_eq_fderiv hY).comp Y₀
      (jetRestrictCLM (A := 0) le_rfl (add_const_add_one_le B k)).contDiff.contDiffAt
private lemma contDiffAt_sysIterDeriv_nat {n m : ℕ} {ι : Type*} [Fintype ι]
    (sys : GeneralizedDynamics n m) {l₀ r : ℕ} (hl₀ : sys.B ≤ const m (l₀ : ℤ)) (k : ℕ)
    {g : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ)) → (ι → ℝ)} {x₀ : Fin n → ℝ}
    {U₀ : JetSpace 0 (const m ((l₀ + k : ℕ) : ℤ))}
    (hmem : (x₀, jetRestrict le_rfl (hl₀.trans (const_nat_le (Nat.le_add_right l₀ k))) U₀) ∈
      sys.domain) (hg : ContDiffAt ℝ ((r + k : ℕ) : ℕ∞ω) (uncurry g) (x₀, jetRestrict le_rfl
      (const_nat_le (Nat.le_add_right l₀ k)) U₀)) :
    ContDiffAt ℝ (r : ℕ∞ω) (uncurry (sysIterDeriv sys hl₀ k g)) (x₀, U₀) := by
  induction k generalizing r with
  | zero => exact hg.comp (x₀, U₀) (contDiff_fst.prodMk ((jetRestrictCLM (A := 0) le_rfl
      (const_nat_le le_rfl)).contDiff.comp contDiff_snd)).contDiffAt
  | succ k ih =>
    have hgk : ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) (uncurry (sysIterDeriv sys hl₀ k g)) (x₀,
        jetRestrict le_rfl (const_nat_le (Nat.le_succ (l₀ + k))) U₀) :=
      ih hmem (hg.of_le (by exact_mod_cast (by omega : r + 1 + k ≤ r + (k + 1))))
    let rB := jetRestrictCLM (m := m) (A' := 0) (A := 0) le_rfl ((hl₀.trans (const_nat_le
      (Nat.le_add_right l₀ k))).trans (const_nat_le (Nat.le_succ _)))
    let rX := prodRestrictNatCLM n m (Nat.le_succ (l₀ + k))
    have hrhs : ContDiffAt ℝ (r : ℕ∞ω) (fun p : (Fin n → ℝ) × _ ↦ sys.rhs p.1 (rB p.2))
        (x₀, U₀) := ((sys.smooth_rhs.contDiffAt (sys.isOpen_domain.mem_nhds hmem)).of_le
      (coe_le_infty _)).comp (x₀, U₀) (contDiff_fst.prodMk (rB.contDiff.comp
      contDiff_snd)).contDiffAt
    have hstep : ContDiffAt ℝ (r : ℕ∞ω) (fun p : (Fin n → ℝ) × _ ↦ jetStepVec (const m
        ((l₀ + k : ℕ) : ℤ)) (jetRestrict le_rfl const_add_one_le_succ p.2)) (x₀, U₀) :=
      (contDiff_pi.mpr fun _ ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd).contDiffAt
    refine (((hgk.fderiv_right (by norm_cast)).comp (x₀, U₀) rX.contDiff.contDiffAt).clm_apply
      (hrhs.prodMk hstep)).congr_of_eventuallyEq ?_
    filter_upwards [rX.continuous.continuousAt.tendsto.eventually
      (eventually_diff_of_contDiff hgk (by exact_mod_cast Nat.succ_pos r))] with p hp
    have hhp : DifferentiableAt ℝ (uncurry (sysIterDeriv sys hl₀ k g)) (p.1, jetRestrict le_rfl
      (const_nat_le (Nat.le_succ (l₀ + k))) p.2) := hp
    dsimp only [uncurry, rX]
    rw [sysIterDeriv_succ, sysLieDeriv_def, Function.comp_apply, prodRestrictNatCLM_apply,
      fderiv_uncurry_vec hhp, partialJacU_def, jetTotalDeriv_def]; rfl
private lemma jetTotalDeriv_prolongMap_nat {m : ℕ} {S : MultiIndex m}
    {Fu : JetSpace 0 S → (Fin m → ℝ)} (K : MultiIndex m) {L : ℕ} (hKL : K ≤ const m (L : ℤ))
    {Y : JetSpace 0 ((S + const m (L : ℤ)) + const m 1)} (hFu : ContDiffAt ℝ ((L + 1 : ℕ) : ℕ∞ω)
      Fu (jetRestrict le_rfl ((le_add_const S (Int.natCast_nonneg L)).trans
      (le_add_const _ one_pos.le)) Y)) (idx : JetIdx 0 K) :
    jetTotalDeriv (prolongMap Fu K hKL) Y idx = jetIterTotalDeriv (idx.2.1 + 1) Fu (jetRestrict
      le_rfl (Pi.le_def.mpr fun _ ↦ by
        have hj := hKL idx.1; have hidx := idx.2.2.2
        simp only [Pi.add_apply, const_apply] at hj hidx ⊢; omega) Y) idx.1 := by
  have hγL : idx.2.1 ≤ L := by
    have hj := hKL idx.1; have hidx := idx.2.2.2; simp only [const_apply] at hj; omega
  let π := jetRestrictCLM (A := 0) le_rfl (add_le_add_right (const_nat_le hγL) S)
  have hγd : DifferentiableAt ℝ (fun W ↦ jetIterTotalDeriv idx.2.1 Fu W idx.1) (π (jetRestrict
      le_rfl (le_add_const _ one_pos.le) Y)) := ((contDiff_apply ℝ (fun _ ↦ ℝ)
    idx.1).contDiffAt.comp _ (contDiffAt_jetIterTotalDeriv_nat _ (hFu.of_le (by
      exact_mod_cast (by omega : 1 + idx.2.1 ≤ L + 1))))).differentiableAt (by decide)
  rw [jetTotalDeriv_apply_eq_fderiv]; change fderiv ℝ ((fun W ↦ jetIterTotalDeriv idx.2.1 Fu W
    idx.1) ∘ π) _ _ = _; rw [fderiv_comp _ hγd π.differentiableAt, ContinuousLinearMap.comp_apply,
    π.fderiv, jetIterTotalDeriv_succ, jetTotalDeriv_apply_eq_fderiv]; rfl

/-- Total derivative of `prolongMap Fu K hKL` at `Y` under `C^∞` smoothness of `Fu`. -/
theorem jetTotalDeriv_prolongMap {m : ℕ} {S : MultiIndex m} {Fu : JetSpace 0 S → (Fin m → ℝ)}
    (K : MultiIndex m) {L : ℕ} (hKL : K ≤ const m (L : ℤ)) {Y : JetSpace 0 ((S + const m (L : ℤ))
    + const m 1)} (hFu : ContDiffAt ℝ ∞ Fu (jetRestrict le_rfl ((le_add_const S
      (Int.natCast_nonneg L)).trans (le_add_const _ one_pos.le)) Y)) (idx : JetIdx 0 K) :
    jetTotalDeriv (prolongMap Fu K hKL) Y idx = jetIterTotalDeriv (idx.2.1 + 1) Fu (jetRestrict
      le_rfl (Pi.le_def.mpr fun _ ↦ by
        have hj := hKL idx.1; have hidx := idx.2.2.2
        simp only [Pi.add_apply, const_apply] at hj hidx ⊢; omega) Y) idx.1 :=
  jetTotalDeriv_prolongMap_nat K hKL (hFu.of_le (coe_le_infty _)) idx

/-- Total derivative of uniform prolongation `prolongMap Fu (const m l) le_rfl` adds `1`. -/
theorem jetTotalDeriv_prolongMap_const {m : ℕ} {S : MultiIndex m}
    {Fu : JetSpace 0 S → (Fin m → ℝ)} (l : ℕ) {Y : JetSpace 0 (S + const m ((l + 1 : ℕ) : ℤ))}
    (hFu : ContDiffAt ℝ ∞ Fu (jetRestrict le_rfl (le_add_const S
      (Int.natCast_nonneg (l + 1))) Y)) :
    jetTotalDeriv (prolongMap Fu (const m (l : ℤ)) le_rfl) (jetRestrict le_rfl
      (add_const_add_one_le S l) Y) = fun idx ↦ prolongMap Fu (const m ((l + 1 : ℕ) : ℤ)) le_rfl Y
        ⟨idx.1, ⟨idx.2.1 + 1, Nat.cast_nonneg _, by
          have := idx.2.2.2; simp only [const_apply] at *; omega⟩⟩ := by
  ext idx; rw [jetTotalDeriv_prolongMap _ le_rfl (by rw [jetRestrict_comp]; exact hFu)]; rfl

/-! ### 3. System Lie Derivatives, Equilibria, and Output Jet Composition -/

/-- Fréchet derivative representation of `sysLieDeriv sys hl g x U`. -/
theorem sysLieDeriv_eq_fderiv {n m : ℕ} {ι : Type*} [Finite ι] (sys : GeneralizedDynamics n m)
    {l : ℕ} (hl : sys.B ≤ const m (l : ℤ)) {g : (Fin n → ℝ) → JetSpace 0 (const m (l : ℤ)) →
    (ι → ℝ)} {x : Fin n → ℝ} {U : JetSpace 0 (const m ((l + 1 : ℕ) : ℤ))} (hg : DifferentiableAt
      ℝ (uncurry g) (x, jetRestrict le_rfl (const_nat_le (Nat.le_succ l)) U)) :
    sysLieDeriv sys hl g x U = fderiv ℝ (uncurry g) (x, jetRestrict le_rfl (const_nat_le
      (Nat.le_succ l)) U) (sys.rhs x (jetRestrict le_rfl (hl.trans (const_nat_le (Nat.le_succ
      l))) U), jetStepVec (const m (l : ℤ)) (jetRestrict le_rfl const_add_one_le_succ U)) := by
  cases nonempty_fintype ι
  rw [sysLieDeriv_def, fderiv_uncurry_vec hg, partialJacU_def, jetTotalDeriv_def]; rfl

/-- Local congruence for `sysLieDeriv` under eventual equality near `(x, jetRestrict ... U)`. -/
theorem sysLieDeriv_congr {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m) {l : ℕ}
    (hl : sys.B ≤ const m (l : ℤ)) {g₁ g₂ : (Fin n → ℝ) → JetSpace 0 (const m (l : ℤ)) → (ι → ℝ)}
    {x : Fin n → ℝ} {U : JetSpace 0 (const m ((l + 1 : ℕ) : ℤ))} (h : uncurry g₁ =ᶠ[𝓝 (x,
      jetRestrict le_rfl (const_nat_le (Nat.le_succ l)) U)] uncurry g₂) :
    sysLieDeriv sys hl g₁ x U = sysLieDeriv sys hl g₂ x U := by
  let U₀ := jetRestrict le_rfl (const_nat_le (Nat.le_succ l)) U
  have hx : (fun x' ↦ g₁ x' U₀) =ᶠ[𝓝 x] (fun x' ↦ g₂ x' U₀) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually h
  have hU : g₁ x =ᶠ[𝓝 U₀] g₂ x := (continuousAt_const.prodMk continuousAt_id).tendsto.eventually h
  rw [sysLieDeriv_def, sysLieDeriv_def, partialJacX_def, partialJacX_def,
    coordJacobian_congr hx, jetTotalDeriv_congr (by simpa only [jetRestrict_comp] using hU)]

/-- Local congruence for `sysIterDeriv` under eventual equality near `(x, jetRestrict ... U)`. -/
theorem sysIterDeriv_congr {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m) {l₀ : ℕ}
    (hl₀ : sys.B ≤ const m (l₀ : ℤ)) (k : ℕ) {g₁ g₂ : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ))
    → (ι → ℝ)} {x : Fin n → ℝ} {U : JetSpace 0 (const m ((l₀ + k : ℕ) : ℤ))} (h : uncurry g₁ =ᶠ[𝓝
      (x, jetRestrict le_rfl (const_nat_le (Nat.le_add_right l₀ k)) U)] uncurry g₂) :
    sysIterDeriv sys hl₀ k g₁ x U = sysIterDeriv sys hl₀ k g₂ x U := by
  induction k generalizing x with | zero => exact h.self_of_nhds | succ k ih =>
    rw [sysIterDeriv_succ, sysIterDeriv_succ]; refine sysLieDeriv_congr sys _ ?_
    filter_upwards [(continuous_fst.prodMk ((contDiff_jetRestrict (A := 0) le_rfl (const_nat_le
      (Nat.le_add_right l₀ k))).continuous.comp continuous_snd)).continuousAt.tendsto.eventually
      (by simpa only [Function.comp_def, jetRestrict_comp] using h.eventually_nhds)] with _ hp
    exact ih hp

/-- System Lie derivative commutes with jet restriction on the input jet. -/
theorem sysLieDeriv_comp_restrict {n m : ℕ} {ι : Type*} [Finite ι]
    (sys : GeneralizedDynamics n m) {l₁ l₂ : ℕ} (h₁₂ : l₁ ≤ l₂) (hl₁ : sys.B ≤ const m (l₁ : ℤ))
    (hl₂ : sys.B ≤ const m (l₂ : ℤ)) {g₁ : (Fin n → ℝ) → JetSpace 0 (const m (l₂ : ℤ)) → (ι → ℝ)}
    {g₂ : (Fin n → ℝ) → JetSpace 0 (const m (l₁ : ℤ)) → (ι → ℝ)} {x : Fin n → ℝ}
    {U : JetSpace 0 (const m ((l₂ + 1 : ℕ) : ℤ))} (hg₂ : DifferentiableAt ℝ (uncurry g₂) (x,
      jetRestrict le_rfl (const_nat_le (Nat.le_trans h₁₂ (Nat.le_succ l₂))) U))
    (hcongr : uncurry g₁ =ᶠ[𝓝 (x, jetRestrict le_rfl (const_nat_le (Nat.le_succ l₂)) U)]
      fun p ↦ g₂ p.1 (jetRestrict le_rfl (const_nat_le h₁₂) p.2)) :
    sysLieDeriv sys hl₂ g₁ x U = sysLieDeriv sys hl₁ g₂ x (jetRestrict le_rfl
      (const_nat_le (Nat.add_le_add_right h₁₂ 1)) U) := by
  let π := prodRestrictNatCLM n m h₁₂
  let p₀ := (x, jetRestrict le_rfl (const_nat_le (Nat.le_succ l₂)) U)
  have hg₂' : DifferentiableAt ℝ (uncurry g₂) (π p₀) := hg₂
  have hg₁ : DifferentiableAt ℝ (uncurry fun x' U' ↦ (uncurry g₂ ∘ π) (x', U')) p₀ :=
    hg₂'.comp p₀ π.differentiableAt
  rw [sysLieDeriv_congr sys hl₂ (g₂ := fun x' U' ↦ (uncurry g₂ ∘ π) (x', U')) hcongr,
    sysLieDeriv_eq_fderiv sys hl₂ hg₁,
    sysLieDeriv_eq_fderiv sys hl₁ (by simpa [jetRestrict_comp] using hg₂)]
  change fderiv ℝ (uncurry g₂ ∘ π) p₀ _ = _
  rw [fderiv_comp p₀ hg₂' π.differentiableAt, ContinuousLinearMap.comp_apply, π.fderiv]; rfl

/-- Compatibility of `sysOutputJet` with jet restriction in output order and input horizon. -/
lemma jetRestrict_sysOutputJet {n m : ℕ} (sys : GeneralizedDynamics n m) {l₀ : ℕ}
    (hl₀ : sys.B ≤ const m (l₀ : ℤ)) (φ : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ)) →
    (Fin m → ℝ)) {M₁ M₂ : MultiIndex m} (hM : M₁ ≤ M₂) {L₁ L₂ : ℕ} (hL₁₂ : L₁ ≤ L₂) (hML₁ : ∀ j,
    M₁ j ≤ ((L₁ - l₀ : ℕ) : ℤ)) (hL₁ : l₀ ≤ L₁) (hML₂ : ∀ j, M₂ j ≤ ((L₂ - l₀ : ℕ) : ℤ)) (hL₂ :
    l₀ ≤ L₂) (x : Fin n → ℝ) (U : JetSpace 0 (const m (L₂ : ℤ))) :
    jetRestrict le_rfl hM (sysOutputJet sys hl₀ φ M₂ hML₂ hL₂ x U) = sysOutputJet sys hl₀ φ M₁
      hML₁ hL₁ x (jetRestrict le_rfl (const_nat_le hL₁₂) U) := rfl

/-- Equilibrium vanishing of `sysLieDeriv` when `sys.rhs x₀ (eqJet 0 sys.B u₀) = 0`. -/
theorem sysLieDeriv_eqJet_of_rhs_eq_zero {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m)
    {l : ℕ} (hl : sys.B ≤ const m (l : ℤ)) (g : (Fin n → ℝ) → JetSpace 0 (const m (l : ℤ)) →
    (ι → ℝ)) {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (hrhs : sys.rhs x₀ (eqJet 0 sys.B u₀) = 0) :
    sysLieDeriv sys hl g x₀ (eqJet 0 (const m ((l + 1 : ℕ) : ℤ)) u₀) = 0 := by
  simp only [sysLieDeriv_def, jetRestrict_eqJet, hrhs, Matrix.mulVec_zero, jetTotalDeriv_eqJet,
    add_zero]

/-- Equilibrium vanishing of positive-order `sysIterDeriv` when `sys.rhs = 0`. -/
theorem sysIterDeriv_eqJet_succ {n m : ℕ} {ι : Type*} (sys : GeneralizedDynamics n m) {l₀ : ℕ}
    (hl₀ : sys.B ≤ const m (l₀ : ℤ)) (k : ℕ) (φ : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ)) →
    (ι → ℝ)) {x₀ : Fin n → ℝ} {u₀ : Fin m → ℝ} (hrhs : sys.rhs x₀ (eqJet 0 sys.B u₀) = 0) :
    sysIterDeriv sys hl₀ (k + 1) φ x₀ (eqJet 0 (const m ((l₀ + (k + 1) : ℕ) : ℤ)) u₀) = 0 := by
  rw [sysIterDeriv_succ]; exact sysLieDeriv_eqJet_of_rhs_eq_zero sys _ _ hrhs

private lemma sysLieDeriv_comp_sysOutputJet_nat {n m : ℕ} {ι : Type*} [Finite ι]
    (sys : GeneralizedDynamics n m) {l₀ : ℕ} (hl₀ : sys.B ≤ const m (l₀ : ℤ))
    {φ : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ)) → (Fin m → ℝ)} (M : MultiIndex m) {L : ℕ}
    (hML : ∀ j, M j ≤ ((L - l₀ : ℕ) : ℤ)) (hL : l₀ ≤ L) (H : JetSpace 0 M → (ι → ℝ))
    {x : Fin n → ℝ} {U : JetSpace 0 (const m ((L + 1 : ℕ) : ℤ))} (hmem : (x, jetRestrict le_rfl
      (hl₀.trans (const_nat_le (Nat.le_succ_of_le hL))) U) ∈ sys.domain)
    (hφ : ContDiffAt ℝ ((L - l₀ + 1 : ℕ) : ℕ∞ω) (uncurry φ) (x, jetRestrict le_rfl (const_nat_le
      (Nat.le_succ_of_le hL)) U)) (hH : DifferentiableAt ℝ H (sysOutputJet sys hl₀ φ M hML hL x
      (jetRestrict le_rfl (const_nat_le (Nat.le_succ L)) U))) :
    sysLieDeriv sys (hl₀.trans (const_nat_le hL)) (fun x' U' ↦ H (sysOutputJet sys hl₀ φ M hML hL
      x' U')) x U = jetTotalDeriv H (sysOutputJet sys hl₀ φ (M + const m 1) (fun j ↦ by
        have h := hML j; simp only [Pi.add_apply, const_apply]; omega)
      (Nat.le_succ_of_le hL) x U) := by
  cases nonempty_fintype ι; let U₀ := jetRestrict le_rfl (const_nat_le (Nat.le_succ L)) U
  have hdiff_β : ∀ (β : ℕ) (_ : β ≤ L - l₀), DifferentiableAt ℝ (uncurry (sysIterDeriv sys hl₀
      β φ)) (x, jetRestrict le_rfl (const_nat_le (by omega : l₀ + β ≤ L)) U₀) := fun β hβ ↦
    (contDiffAt_sysIterDeriv_nat sys hl₀ β hmem
      (hφ.of_le (by exact_mod_cast (by omega : 1 + β ≤ L - l₀ + 1)))).differentiableAt
      (by decide)
  let π (β : ℕ) (hβ : β ≤ L - l₀) := prodRestrictNatCLM n m (by omega : l₀ + β ≤ L)
  have hidx_β : ∀ idx : JetIdx 0 M, idx.2.1 ≤ L - l₀ := fun idx ↦ by
    have := hML idx.1; have := idx.2.2.2; omega
  have hΦ_has : HasFDerivAt (uncurry (sysOutputJet sys hl₀ φ M hML hL)) (ContinuousLinearMap.pi
      fun idx ↦ ((ContinuousLinearMap.proj (R := ℝ) idx.1).comp (fderiv ℝ (uncurry
        (sysIterDeriv sys hl₀ idx.2.1 φ)) (π idx.2.1 (hidx_β idx) (x, U₀)))).comp
        (π idx.2.1 (hidx_β idx))) (x, U₀) := hasFDerivAt_pi.mpr fun ⟨j, ⟨β, h0, hM⟩⟩ ↦ by
    have hβ := hidx_β ⟨j, ⟨β, h0, hM⟩⟩
    exact ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp (π β hβ (x, U₀))
      (hdiff_β β hβ).hasFDerivAt).comp (x, U₀) (π β hβ).hasFDerivAt
  have hcomp_fd := hH.hasFDerivAt.comp (x, U₀) hΦ_has
  have hcomp : DifferentiableAt ℝ (uncurry fun x' U' ↦
      H (sysOutputJet sys hl₀ φ M hML hL x' U')) (x, U₀) := hcomp_fd.differentiableAt
  rw [sysLieDeriv_eq_fderiv sys (hl₀.trans (const_nat_le hL)) hcomp]
  change (fderiv ℝ (H ∘ uncurry (sysOutputJet sys hl₀ φ M hML hL)) (x, U₀)) _ = _
  rw [hcomp_fd.fderiv, ContinuousLinearMap.comp_apply, jetTotalDeriv_eq_fderiv (by
    rw [jetRestrict_sysOutputJet (L₁ := L) (L₂ := L + 1) _ _ _ _ (Nat.le_succ L)]; exact hH)]
  congr 1; ext ⟨j, ⟨β, _, hM⟩⟩; rw [ContinuousLinearMap.pi_apply]
  have hβ : β ≤ L - l₀ := by have := hML j; omega
  exact (congr_fun (sysLieDeriv_eq_fderiv sys (hl₀.trans (const_nat_le (Nat.le_add_right l₀ β)))
    (U := jetRestrict le_rfl (const_nat_le (by omega : (l₀ + β) + 1 ≤ L + 1)) U)
    (hdiff_β β hβ)) j).symm

/-- Lie derivative of `H ∘ sysOutputJet` equals `jetTotalDeriv H` at the prolonged output jet. -/
theorem sysLieDeriv_comp_sysOutputJet {n m : ℕ} {ι : Type*} [Finite ι]
    (sys : GeneralizedDynamics n m) {l₀ : ℕ} (hl₀ : sys.B ≤ const m (l₀ : ℤ))
    {φ : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ)) → (Fin m → ℝ)} (M : MultiIndex m) {L : ℕ}
    (hML : ∀ j, M j ≤ ((L - l₀ : ℕ) : ℤ)) (hL : l₀ ≤ L) (H : JetSpace 0 M → (ι → ℝ))
    {x : Fin n → ℝ} {U : JetSpace 0 (const m ((L + 1 : ℕ) : ℤ))} (hmem : (x, jetRestrict le_rfl
      (hl₀.trans (const_nat_le (Nat.le_succ_of_le hL))) U) ∈ sys.domain)
    (hφ : ContDiffAt ℝ ∞ (uncurry φ) (x, jetRestrict le_rfl (const_nat_le
      (Nat.le_succ_of_le hL)) U)) (hH : DifferentiableAt ℝ H (sysOutputJet sys hl₀ φ M hML hL x
      (jetRestrict le_rfl (const_nat_le (Nat.le_succ L)) U))) :
    sysLieDeriv sys (hl₀.trans (const_nat_le hL)) (fun x' U' ↦ H (sysOutputJet sys hl₀ φ M hML hL
      x' U')) x U = jetTotalDeriv H (sysOutputJet sys hl₀ φ (M + const m 1) (fun j ↦ by
        have h := hML j; simp only [Pi.add_apply, const_apply]; omega)
      (Nat.le_succ_of_le hL) x U) :=
  sysLieDeriv_comp_sysOutputJet_nat sys hl₀ M hML hL H hmem (hφ.of_le (coe_le_infty _)) hH

/-! ### 4. Inductive Flatness Inverse Criteria -/

private def jetExtend {m : ℕ} (M N : MultiIndex m) (seq : ℕ → Fin m → ℝ) (Y : JetSpace 0 M) :
    JetSpace 0 N := fun ⟨j, ⟨α, h0, _⟩⟩ ↦ if h : (α : ℤ) ≤ M j then Y ⟨j, ⟨α, h0, h⟩⟩ else seq α j
private lemma continuous_jetExtend {m : ℕ} (M N : MultiIndex m) (seq : ℕ → Fin m → ℝ) :
    Continuous (jetExtend M N seq) := continuous_pi fun _ ↦ by
  dsimp only [jetExtend]; split_ifs <;> [exact continuous_apply _; exact continuous_const]
private lemma jetExtend_jetOfSeq {m : ℕ} (M N : MultiIndex m) (seq : ℕ → Fin m → ℝ) :
    jetExtend M N seq (jetOfSeq 0 M seq) = jetOfSeq 0 N seq := by
  ext ⟨j, ⟨α, _, _⟩⟩; dsimp only [jetExtend]; split_ifs <;> rfl
private lemma jetRestrict_jetExtend {m : ℕ} {M N B : MultiIndex m} (seq : ℕ → Fin m → ℝ)
    (hBN : B ≤ N) (hBM : B ≤ M) (Y : JetSpace 0 M) :
    jetRestrict le_rfl hBN (jetExtend M N seq Y) = jetRestrict le_rfl hBM Y := by
  ext ⟨j, ⟨α, _, hα⟩⟩; rw [jetRestrict_def, jetRestrict_def]; dsimp only [jetExtend]
  split_ifs with h <;> [rfl; exact (h (hα.trans (hBM j))).elim]
private lemma prolongMap_jetExtend {m : ℕ} {S K₁ K₂ M₁ N : MultiIndex m}
    {Fu : JetSpace 0 S → (Fin m → ℝ)} (ySeq₀ : ℕ → Fin m → ℝ) {L₁ L₂ : ℕ}
    (hKL₁ : K₁ ≤ const m (L₁ : ℤ)) (hK : K₁ ≤ K₂) (hKL₂ : K₂ ≤ const m (L₂ : ℤ))
    (hS₁ : S + const m (L₁ : ℤ) ≤ N) (hS₂ : S + const m (L₂ : ℤ) ≤ M₁) (Y : JetSpace 0 M₁) :
    prolongMap Fu K₁ hKL₁ (jetRestrict le_rfl hS₁ (jetExtend M₁ N ySeq₀ Y)) =
      jetRestrict le_rfl hK (prolongMap Fu K₂ hKL₂ (jetRestrict le_rfl hS₂ Y)) := by
  ext ⟨j, ⟨γ, _, hγ⟩⟩; conv_lhs => rw [prolongMap_def]
  conv_rhs => rw [jetRestrict_def, prolongMap_def]
  dsimp only; congr 1; rw [jetRestrict_comp, jetRestrict_comp]; exact jetRestrict_jetExtend ySeq₀
    ((add_le_add_right (const_nat_le (Int.ofNat_le.mp (hγ.trans (hKL₁ j)))) S).trans hS₁)
    ((add_le_add_right (const_nat_le (Int.ofNat_le.mp (hγ.trans ((hK j).trans (hKL₂ j)))))
      S).trans hS₂) Y
private lemma le_add_natBound {m : ℕ} {S : MultiIndex m} (hS : 0 ≤ S) (l₀ γ : ℕ) (j : Fin m) :
    (γ : ℤ) ≤ (l₀ + natBound (S + const m (γ : ℤ)) : ℕ) := by
  have h := le_const_natBound_add (S + const m (γ : ℤ)) l₀ j
  have hSj : 0 ≤ S j := hS j; simp only [Pi.add_apply, const_apply] at h; omega

/-- Inductive derivation of `GeneralizedFlatOutput.right_inv` for all `k : ℕ`. -/
theorem right_inv_of_ode_compat_and_zero {n m : ℕ} (sys : GeneralizedDynamics n m)
    {x₀ : Fin n → ℝ} {uSeq₀ ySeq₀ : ℕ → Fin m → ℝ} {l₀ : ℕ} (hl₀ : sys.B ≤ const m (l₀ : ℤ))
    {φ : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ)) → (Fin m → ℝ)} {R S : MultiIndex m}
    {Fx : JetSpace 0 (R - const m 1) → (Fin n → ℝ)} {Fu : JetSpace 0 S → (Fin m → ℝ)}
    (hmem : (x₀, jetOfSeq 0 sys.B uSeq₀) ∈ sys.domain) (hφ : ContDiffAt ℝ ∞ (uncurry φ) (x₀,
      jetOfSeq 0 (const m (l₀ : ℤ)) uSeq₀)) (hFx : ContDiffAt ℝ ∞ Fx (jetOfSeq 0 (R - const m 1)
      ySeq₀)) (hFu : ContDiffAt ℝ ∞ Fu (jetOfSeq 0 S ySeq₀)) (hFx_base : Fx (jetOfSeq 0 (R -
      const m 1) ySeq₀) = x₀) (hFu_base : ∀ γ : ℕ, jetIterTotalDeriv γ Fu (jetOfSeq 0 (S + const
      m (γ : ℤ)) ySeq₀) = uSeq₀ γ)
    (hode : let K_B := natBound sys.B; let M := R ⊔ (S + const m (K_B : ℤ))
      ∀ᶠ Y in 𝓝 (jetOfSeq 0 M ySeq₀), jetTotalDeriv Fx (jetRestrict le_rfl (fun j ↦ by
        simpa only [Pi.add_apply, Pi.sub_apply, const_apply, sub_add_cancel] using
          (le_sup_left : R ≤ M) j) Y) = sys.rhs (Fx (jetRestrict le_rfl (fun j ↦ by
        simpa only [Pi.sub_apply, const_apply] using (sub_le_self (R j) zero_le_one).trans
          ((le_sup_left : R ≤ M) j)) Y)) (prolongMap Fu sys.B (le_const_natBound sys.B)
        (jetRestrict le_rfl le_sup_right Y)))
    (hbase : let M := (R - const m 1) ⊔ (S + const m (l₀ : ℤ)) ⊔ const m 0
      ∀ᶠ Y in 𝓝 (jetOfSeq 0 M ySeq₀), φ (Fx (jetRestrict le_rfl (le_trans le_sup_left le_sup_left)
        Y)) (prolongMap Fu (const m (l₀ : ℤ)) le_rfl (jetRestrict le_rfl (le_trans le_sup_right
        le_sup_left) Y)) = fun j ↦ Y ⟨j, ⟨0, Nat.cast_nonneg 0, by simpa only [const_apply,
          Nat.cast_zero] using (le_sup_right : const m (0 : ℤ) ≤ M) j⟩⟩) :
    ∀ k : ℕ, let M := (R - const m 1) ⊔ (S + const m ((l₀ + k : ℕ) : ℤ)) ⊔ const m (k : ℤ)
      ∀ᶠ Y in 𝓝 (jetOfSeq 0 M ySeq₀), sysIterDeriv sys hl₀ k φ (Fx (jetRestrict le_rfl
        (le_trans le_sup_left le_sup_left) Y)) (prolongMap Fu (const m ((l₀ + k : ℕ) : ℤ)) le_rfl
        (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) Y)) = fun j ↦ Y ⟨j, ⟨k,
        Nat.cast_nonneg k, (le_sup_right : const m (k : ℤ) ≤ M) j⟩⟩ := by
  intro k; induction k with | zero => exact hbase | succ k ih =>
    let c := const m; let M_k := (R - c 1) ⊔ (S + c ((l₀ + k : ℕ) : ℤ)) ⊔ c (k : ℤ)
    let M₁ := (R - c 1) ⊔ (S + c ((l₀ + (k + 1) : ℕ) : ℤ)) ⊔ c ((k + 1 : ℕ) : ℤ)
    let M_ode := R ⊔ (S + c (natBound sys.B : ℤ)); let N := (M_k + c 1) ⊔ M_ode
    let hR_k : R - c 1 ≤ M_k := le_sup_left.trans le_sup_left
    let hS_k : S + c ((l₀ + k : ℕ) : ℤ) ≤ M_k := le_sup_right.trans le_sup_left
    let hR_1 : R - c 1 ≤ M₁ := le_sup_left.trans le_sup_left
    let hS_1 : S + c ((l₀ + (k + 1) : ℕ) : ℤ) ≤ M₁ := le_sup_right.trans le_sup_left
    let hM_kN : M_k ≤ N := (le_add_const M_k one_pos.le).trans le_sup_left
    let hRN := hR_k.trans hM_kN; let hSN := hS_k.trans hM_kN
    let A : JetSpace 0 M_k → (Fin n → ℝ) := fun Z ↦ Fx (jetRestrict le_rfl hR_k Z)
    let C : JetSpace 0 M_k → JetSpace 0 (c ((l₀ + k : ℕ) : ℤ)) := fun Z ↦
      prolongMap Fu (c ((l₀ + k : ℕ) : ℤ)) le_rfl (jetRestrict le_rfl hS_k Z)
    have hpro_cd := contDiffAt_prolongMap (c ((l₀ + k : ℕ) : ℤ)) le_rfl (Fu := Fu)
      (jetRestrict_jetOfSeq _ _ _ ▸ hFu)
    have hiter_cd := contDiffAt_sysIterDeriv sys hl₀ k (g := φ) (by
      rw [jetRestrict_jetOfSeq]; exact hmem) (by rw [jetRestrict_jetOfSeq]; exact hφ)
    have hpro_base : prolongMap Fu (c ((l₀ + k : ℕ) : ℤ)) le_rfl (jetOfSeq 0 _ ySeq₀) =
        jetOfSeq 0 _ uSeq₀ := by
      ext ⟨j, ⟨γ, h0, hK⟩⟩
      rw [prolongMap_apply _ _ _ _ j γ h0 hK, jetRestrict_jetOfSeq, hFu_base]; rfl
    have hev_W := (eventually_comp_jetRestrict hM_kN ih.eventually_nhds).and <|
      (eventually_comp_jetRestrict hRN (eventually_diff_of_contDiff hFx (by decide))).and <|
      (eventually_comp_jetRestrict hSN (eventually_diff_of_contDiff hpro_cd (by decide))).and <|
      (((continuousAt_comp_jetRestrict hRN hFx.continuousAt).prodMk (continuousAt_comp_jetRestrict
        hSN hpro_cd.continuousAt)).tendsto.eventually (by
          simp only [c, jetRestrict_jetOfSeq, hFx_base, hpro_base]
          exact eventually_diff_of_contDiff hiter_cd (by decide))).and
      (eventually_comp_jetRestrict (le_sup_right : M_ode ≤ N) hode)
    filter_upwards [(continuous_jetExtend M₁ N ySeq₀).continuousAt.tendsto.eventually
      (jetExtend_jetOfSeq _ _ _ ▸ hev_W), eventually_comp_jetRestrict (le_trans (le_add_const S
      (Int.natCast_nonneg _)) hS_1) (eventually_contDiffAt_nat (l₀ + k + 1) hFu
      (coe_le_infty _))] with Y ⟨hihY, hFxY, hproY, hiterY, hodeY⟩ hFuY
    let W₁ := jetRestrict le_rfl le_sup_left (jetExtend M₁ N ySeq₀ Y)
    let Z := jetRestrict le_rfl (le_add_const M_k one_pos.le) W₁
    let X₁ := Fx (jetRestrict le_rfl hR_1 Y)
    let P₁ := prolongMap Fu (c ((l₀ + (k + 1) : ℕ) : ℤ)) le_rfl (jetRestrict le_rfl hS_1 Y)
    have h_coord : ∀ j : Fin m, (k : ℤ) ≤ M_k j := fun j ↦ (le_sup_right : c (k : ℤ) ≤ M_k) j
    have hrhs_k := jetTotalDeriv_congr (Y := W₁) hihY; rw [jetTotalDeriv_coord h_coord] at hrhs_k
    have hchain := jetTotalDeriv_comp_general (A := A) (C := C) (g := sysIterDeriv sys hl₀ k φ)
      (Y := W₁) (DifferentiableAt.comp (f := jetRestrictCLM le_rfl hR_k) Z hFxY
        (jetRestrictCLM le_rfl hR_k).differentiableAt) (DifferentiableAt.comp (f :=
        jetRestrictCLM le_rfl hS_k) Z hproY (jetRestrictCLM le_rfl hS_k).differentiableAt) hiterY
    have hodeY' : jetTotalDeriv Fx (jetRestrict le_rfl (add_le_add_left hR_k _) W₁) = _ := hodeY
    have hjetA : jetTotalDeriv A W₁ = sys.rhs X₁ (jetRestrict le_rfl (hl₀.trans (const_nat_le
        (Nat.le_add_right l₀ (k + 1)))) P₁) := by
      rw [jetTotalDeriv_comp_restrict hR_k (add_le_add_left hR_k _) (Y := W₁) hFxY .rfl, hodeY',
        jetRestrict_comp, jetRestrict_comp, jetRestrict_jetExtend _ hRN hR_1 Y,
        prolongMap_jetExtend ySeq₀ _ _ le_rfl (le_sup_right.trans le_sup_right) hS_1 Y]
    have hjetC : jetTotalDeriv C W₁ = fun idx ↦ P₁ ⟨idx.1, ⟨idx.2.1 + 1, Nat.cast_nonneg _, by
          have := idx.2.2.2; simp only [c, const_apply] at *; omega⟩⟩ := by
      rw [jetTotalDeriv_comp_restrict hS_k (add_le_add_left hS_k _) (Y := W₁) hproY .rfl,
        show jetRestrict le_rfl (add_le_add_left hS_k _) W₁ = jetRestrict le_rfl
          (add_const_add_one_le S (l₀ + k)) (jetRestrict le_rfl hS_1 Y) from by
            dsimp only [W₁]; rw [jetRestrict_comp, jetRestrict_comp, jetRestrict_jetExtend ySeq₀]]
      ext idx; refine (jetTotalDeriv_prolongMap_nat _ le_rfl ?_ idx).trans rfl
      rw [jetRestrict_comp, jetRestrict_comp]; exact hFuY
    have hAZ : A Z = X₁ := congrArg Fx (jetRestrict_jetExtend ySeq₀ hRN hR_1 Y)
    have hCZ : C Z = jetRestrict le_rfl (const_nat_le (Nat.le_succ (l₀ + k))) P₁ :=
      prolongMap_jetExtend ySeq₀ le_rfl _ le_rfl hSN hS_1 Y
    have hk1 : ∀ j, ((k + 1 : ℕ) : ℤ) ≤ M₁ j := fun j ↦ (le_sup_right : c _ ≤ M₁) j
    have hext_k1 : (fun j ↦ W₁ ⟨j, ⟨k + 1, Nat.cast_nonneg (k + 1), by
        have := h_coord j; simp only [c, Pi.add_apply, const_apply] at ⊢; omega⟩⟩) =
        fun j ↦ Y ⟨j, ⟨k + 1, Nat.cast_nonneg (k + 1), hk1 j⟩⟩ := by
      ext j; simp only [W₁, jetRestrict_def, jetExtend]
      split_ifs with h <;> [rfl; exact (h (hk1 j)).elim]
    change jetTotalDeriv (fun x ↦ sysIterDeriv sys hl₀ k φ (A x) (C x)) W₁ = _ at hrhs_k
    rw [← hrhs_k, hchain, hjetA, hjetC, hAZ, hCZ, partialJacU_def] at hext_k1
    rw [sysIterDeriv_succ, sysLieDeriv_def, jetTotalDeriv_def, jetRestrict_comp]; exact hext_k1

/-- Inductive derivation of `GeneralizedFlatOutput.left_inv_input` for all `γ : ℕ`. -/
theorem left_inv_input_of_zero {n m : ℕ} (sys : GeneralizedDynamics n m) {x₀ : Fin n → ℝ}
    {uSeq₀ ySeq₀ : ℕ → Fin m → ℝ} {l₀ : ℕ} (hl₀ : sys.B ≤ const m (l₀ : ℤ))
    {φ : (Fin n → ℝ) → JetSpace 0 (const m (l₀ : ℤ)) → (Fin m → ℝ)} {S : MultiIndex m}
    (hS : 0 ≤ S) {Fu : JetSpace 0 S → (Fin m → ℝ)} (hmem : (x₀, jetOfSeq 0 sys.B uSeq₀) ∈
      sys.domain) (hφ : ContDiffAt ℝ ∞ (uncurry φ) (x₀, jetOfSeq 0 (const m (l₀ : ℤ)) uSeq₀))
    (hFu : ContDiffAt ℝ ∞ Fu (jetOfSeq 0 S ySeq₀)) (houtput_base : ∀ β : ℕ, sysIterDeriv sys hl₀
      β φ x₀ (jetOfSeq 0 (const m ((l₀ + β : ℕ) : ℤ)) uSeq₀) = ySeq₀ β)
    (hbase : let K_S := natBound S
      ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (const m ((l₀ + K_S : ℕ) : ℤ)) uSeq₀), Fu (sysOutputJet sys hl₀
        φ S (fun j ↦ by have h := le_const_natBound_self S j; omega) (Nat.le_add_right l₀ K_S)
        Z.1 Z.2) = fun j ↦ Z.2 ⟨j, ⟨0, Nat.cast_nonneg 0, by simp only [const_apply]; omega⟩⟩) :
    ∀ γ : ℕ, let K_S := natBound (S + const m (γ : ℤ))
      ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (const m ((l₀ + K_S : ℕ) : ℤ)) uSeq₀), jetIterTotalDeriv γ Fu
        (sysOutputJet sys hl₀ φ (S + const m (γ : ℤ))
          (fun j ↦ by have h := le_const_natBound_self (S + const m (γ : ℤ)) j; omega)
          (Nat.le_add_right l₀ K_S) Z.1 Z.2) = fun j ↦ Z.2 ⟨j, ⟨γ, Nat.cast_nonneg γ, by
            simpa only [const_apply] using le_add_natBound hS l₀ γ j⟩⟩ := by
  intro γ; induction γ with
  | zero => exact (eventually_prod_jetRestrict (const_nat_le (Nat.add_le_add_left (by
      simp [natBound_def] : natBound S ≤ natBound (S + const m ((0 : ℕ) : ℤ))) l₀))
      hbase).mono fun _ h ↦ h
  | succ γ ih =>
    by_cases hm0 : m = 0
    · subst hm0; exact Filter.Eventually.of_forall fun _ ↦ funext fun j ↦ j.elim0
    · let c := const m; let Kγ := natBound (S + c (γ : ℤ))
      let Kγ1 := natBound (S + c ((γ + 1 : ℕ) : ℤ))
      let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
      have hK_step : Kγ + 1 ≤ Kγ1 := Nat.succ_le_of_lt <| Finset.sum_lt_sum (fun j _ ↦ by
        have h0j : (0 : ℤ) ≤ S j := hS j; simp only [c, Pi.add_apply, const_apply]; omega) ⟨j₀,
        Finset.mem_univ _, by
          have h0j₀ : (0 : ℤ) ≤ S j₀ := hS j₀; simp only [c, Pi.add_apply, const_apply]; omega⟩
      have hSγ : ∀ j, (S + c (γ : ℤ)) j ≤ (((l₀ + Kγ) - l₀ : ℕ) : ℤ) := fun j ↦ by
        have := le_const_natBound_self (S + c (γ : ℤ)) j; omega
      let Gγ := fun x' (U' : JetSpace 0 (c ((l₀ + Kγ : ℕ) : ℤ))) ↦ jetIterTotalDeriv γ Fu
        (sysOutputJet sys hl₀ φ (S + c (γ : ℤ)) hSγ (Nat.le_add_right l₀ Kγ) x' U')
      let Rγ := fun (_ : Fin n → ℝ) (U' : JetSpace 0 (c ((l₀ + Kγ : ℕ) : ℤ))) (j : Fin m) ↦ U'
        ⟨j, ⟨γ, Nat.cast_nonneg γ, by simpa [c] using le_add_natBound hS l₀ γ j⟩⟩
      have hFuγ_cd := contDiffAt_jetIterTotalDeriv γ (jetRestrict_jetOfSeq _ _ _ ▸ hFu)
      have hout_base : sysOutputJet sys hl₀ φ (S + c (γ : ℤ)) hSγ (Nat.le_add_right l₀ Kγ) x₀
          (jetOfSeq 0 _ uSeq₀) = jetOfSeq 0 _ ySeq₀ := by
        ext ⟨j, ⟨β, _, _⟩⟩; simp only [sysOutputJet_def, jetRestrict_jetOfSeq, houtput_base]; rfl
      have hout_cont := (contDiffAt_sysOutputJet sys hl₀ _ hSγ (Nat.le_add_right l₀ Kγ) (φ := φ)
        (by rw [jetRestrict_jetOfSeq]; exact hmem) (by
          rw [jetRestrict_jetOfSeq]; exact hφ)).continuousAt
      let hstep_le : (l₀ + Kγ) + 1 ≤ l₀ + Kγ1 := by omega
      let hK_succ := Nat.le_succ_of_le (Nat.le_add_right l₀ Kγ)
      have hev_Z := eventually_prod_jetRestrict (const_nat_le hstep_le) <|
        (eventually_prod_jetRestrict (hl₀.trans (const_nat_le hK_succ))
          (sys.isOpen_domain.mem_nhds hmem)).and <| (eventually_prod_jetRestrict
          (const_nat_le hK_succ) (eventually_contDiffAt_nat ((l₀ + Kγ) - l₀ + 1) hφ
          (coe_le_infty _))).and <| eventually_prod_jetRestrict (const_nat_le (Nat.le_succ _))
          ((hout_cont.tendsto.eventually (hout_base ▸ eventually_diff_of_contDiff hFuγ_cd
            (by decide))).and ih.eventually_nhds)
      filter_upwards [hev_Z] with Z ⟨hmemZ, hφZ, hHZ, hihZ⟩
      let U_step := jetRestrict le_rfl (const_nat_le hstep_le) Z.2
      have hlie_eq := sysLieDeriv_congr sys (hl₀.trans (const_nat_le (Nat.le_add_right l₀ Kγ)))
        (hihZ.mono fun _ h ↦ h : uncurry Gγ =ᶠ[𝓝 _] uncurry Rγ)
      have hLHS := sysLieDeriv_comp_sysOutputJet_nat sys hl₀ (S + c (γ : ℤ)) hSγ
        (Nat.le_add_right l₀ Kγ) (jetIterTotalDeriv γ Fu) hmemZ hφZ hHZ
      have hRHS : sysLieDeriv sys (hl₀.trans (const_nat_le (Nat.le_add_right l₀ Kγ))) Rγ Z.1
          U_step = fun j ↦ Z.2 ⟨j, ⟨γ + 1, Nat.cast_nonneg (γ + 1), by
            simpa only [c, const_apply] using le_add_natBound hS l₀ (γ + 1) j⟩⟩ := by
        rw [sysLieDeriv_def, partialJacX_def, coordJacobian_const, Matrix.zero_mulVec, zero_add]
        exact jetTotalDeriv_coord (fun j ↦ by simpa [c] using le_add_natBound hS l₀ γ j) _
      rw [hLHS, hRHS] at hlie_eq; rw [← hlie_eq, jetIterTotalDeriv_succ]; rfl

end Papers.arxiv_2402_05023
