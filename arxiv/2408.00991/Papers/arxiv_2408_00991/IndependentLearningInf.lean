module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.IndependentLearningCoupled

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Independent Learning for Infinitely Many Players: Online Iterates and Corollary 2.1

Formalization of the online independent learning updates (`\label{ind_learn1}`,
`\label{ind_learn2}`), stopping-time subsampling identities, and Corollary 2.1 (`\label{sgd_inf}`)
of Section 2.2 (`\label{ind_learn_inf}`) of Erhan Bayraktar and Ali D. Kara, *Learning with Linear
Function Approximations in Mean-Field Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Online independent learning & visit-time subsampling (`\label{ind_learn1}`,
  `\label{ind_learn2}`)**: `indLearnThetaIter`, `indLearnQIter`,
  `indLearnThetaIter_visit_eq_sgdIter`, `indLearnQIter_visit_eq_sgdIter`,
  `tendsto_of_visit_tendsto`, `summable_iff_summable_visit`, `summable_sq_iff_summable_visit_sq`.
- **Corollary 2.1 (`\label{sgd_inf}`)**: `sgdPopLoss_fst_compProd_pmfTargetKernel`,
  `corollary_sgd_inf`, `corollary_sgd_inf_posDef`, `corollary_sgd_inf_of_bottleneck`,
  `corollary_sgd_inf_posDef_of_bottleneck`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

section CorollarySGDInf

/-- Online infinite-population cost parameter iterate (`\label{ind_learn1}`, TeX L858):
`θ_{t+1}(x, u) = θ_t(x, u) + α_t(x, u) Φ(x, u, μ_t) [c(X_t, U_t, μ_t) - Φ(x, u, μ_t)ᵀ θ_t(x, u)]`.
-/
def indLearnThetaIter {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xProc : ℕ → Ω → X) (uProc : ℕ → Ω → U)
    (μProc : ℕ → Ω → PMF X) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => θ₀ x u
  | t + 1, ω =>
    let θ := indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u t ω
    let φ := WithLp.toLp 2 (Φ x u (μProc t ω))
    θ + α t x u ω • ((c (xProc t ω) (uProc t ω) (μProc t ω) - ⟪φ, θ⟫_ℝ) • φ)

/-- Unfolding characterization of `indLearnThetaIter`. -/
theorem indLearnThetaIter_def {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xProc : ℕ → Ω → X) (uProc : ℕ → Ω → U)
    (μProc : ℕ → Ω → PMF X) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (t : ℕ) (ω : Ω) :
    indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u t ω =
      match t with
      | 0 => θ₀ x u
      | m + 1 =>
        let θ := indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u m ω
        let φ := WithLp.toLp 2 (Φ x u (μProc m ω))
        θ + α m x u ω • ((c (xProc m ω) (uProc m ω) (μProc m ω) - ⟪φ, θ⟫_ℝ) • φ) := by
  cases t <;> rfl

@[simp] lemma indLearnThetaIter_zero {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xProc : ℕ → Ω → X) (uProc : ℕ → Ω → U)
    (μProc : ℕ → Ω → PMF X) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (ω : Ω) :
    indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u 0 ω = θ₀ x u := (rfl)

@[simp] lemma indLearnThetaIter_succ {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xProc : ℕ → Ω → X) (uProc : ℕ → Ω → U)
    (μProc : ℕ → Ω → PMF X) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (t : ℕ) (ω : Ω) :
    indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u (t + 1) ω =
      let θ := indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u t ω
      let φ := WithLp.toLp 2 (Φ x u (μProc t ω))
      θ + α t x u ω • ((c (xProc t ω) (uProc t ω) (μProc t ω) - ⟪φ, θ⟫_ℝ) • φ) := (rfl)

/-- Online infinite-population transition-kernel parameter iterate (`\label{ind_learn2}`,
TeX L862):
`Q^j_{t+1}(x, u) = Q^j_t(x, u) + α_t(x, u) Φ(x, u, μ_t) [1_{X_{t+1} = j} - Φ(x, u, μ_t)ᵀ Q^j_t]`.
-/
def indLearnQIter {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xNextProc : ℕ → Ω → X) (μProc : ℕ → Ω → PMF X)
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (j : X) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => Q₀ x u j
  | t + 1, ω =>
    let q := indLearnQIter Φ α xNextProc μProc Q₀ x u j t ω
    let φ := WithLp.toLp 2 (Φ x u (μProc t ω))
    let ind := Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (xNextProc t ω)
    q + α t x u ω • ((ind - ⟪φ, q⟫_ℝ) • φ)

/-- Unfolding characterization of `indLearnQIter`. -/
theorem indLearnQIter_def {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xNextProc : ℕ → Ω → X) (μProc : ℕ → Ω → PMF X)
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (j : X) (t : ℕ) (ω : Ω) :
    indLearnQIter Φ α xNextProc μProc Q₀ x u j t ω =
      match t with
      | 0 => Q₀ x u j
      | m + 1 =>
        let q := indLearnQIter Φ α xNextProc μProc Q₀ x u j m ω
        let φ := WithLp.toLp 2 (Φ x u (μProc m ω))
        let ind := Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (xNextProc m ω)
        q + α m x u ω • ((ind - ⟪φ, q⟫_ℝ) • φ) := by
  cases t <;> rfl

@[simp] lemma indLearnQIter_zero {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xNextProc : ℕ → Ω → X) (μProc : ℕ → Ω → PMF X)
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (j : X) (ω : Ω) :
    indLearnQIter Φ α xNextProc μProc Q₀ x u j 0 ω = Q₀ x u j := (rfl)

@[simp] lemma indLearnQIter_succ {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xNextProc : ℕ → Ω → X) (μProc : ℕ → Ω → PMF X)
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (j : X) (t : ℕ) (ω : Ω) :
    indLearnQIter Φ α xNextProc μProc Q₀ x u j (t + 1) ω =
      let q := indLearnQIter Φ α xNextProc μProc Q₀ x u j t ω
      let φ := WithLp.toLp 2 (Φ x u (μProc t ω))
      let ind := Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) (xNextProc t ω)
      q + α t x u ω • ((ind - ⟪φ, q⟫_ℝ) • φ) := (rfl)

/-- Piecewise-constant invariance of online iterates between visit times `τ`. -/
lemma const_on_Ioo_visit {E : Type*} {vSeq : ℕ → E} {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hconst : ∀ t, t ∉ Set.range τ → vSeq (t + 1) = vSeq t) :
    (∀ t ≤ τ 0, vSeq t = vSeq 0) ∧
      ∀ (k t : ℕ), τ k + 1 ≤ t → t ≤ τ (k + 1) → vSeq t = vSeq (τ k + 1) := by
  refine ⟨fun t ht ↦ ?_, fun k t hlo hhi ↦ ?_⟩
  · induction t with
    | zero => rfl
    | succ t ih =>
      have hnot : t ∉ Set.range τ := by
        rintro ⟨m, rfl⟩
        exact absurd (hτ.monotone (Nat.zero_le m)) (by omega)
      rw [hconst t hnot, ih (by omega)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
    clear hlo
    induction d with
    | zero => rfl
    | succ d ih =>
      have hnot : (τ k + 1 + d) ∉ Set.range τ := by
        rintro ⟨m, hm⟩
        by_cases hmk : m ≤ k
        · have := hτ.monotone hmk; omega
        · have := hτ.monotone (show k + 1 ≤ m by omega); omega
      rw [Nat.add_succ, hconst (τ k + 1 + d) hnot, ih (by omega)]

/-- Half-step rescaling matching `v + a • ((y - ip) • φ)` with `sgdIter`'s `-2` gradient convention.
-/
lemma visit_step_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (v φ : E) (a y ip : ℝ) :
    v + a • ((y - ip) • φ) = v - ((1 / 2 : ℝ) * a) • ((2 * (ip - y)) • φ) := by
  rw [smul_smul, smul_smul, sub_eq_add_neg v, ← neg_smul]
  congr 2
  ring

/-- **Visit-time subsampling identity for `indLearnThetaIter`** (Corollary 2.1 proof,
TeX L903--909): if `τ` strictly enumerates visits `(X_{τ k}, U_{τ k}) = (x, u)` and
`α_t(x, u) = 0` outside `Set.range τ`, then `θ_{τ k}(x, u)` equals `sgdIter` driven by
`k ↦ μ_{τ k}` with step size `(1 / 2) * α_{τ k}(x, u)`. -/
theorem indLearnThetaIter_visit_eq_sgdIter {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (c : X → U → PMF X → ℝ)
    (α : ℕ → X → U → Ω → ℝ) (xProc : ℕ → Ω → X) (uProc : ℕ → Ω → U)
    (μProc : ℕ → Ω → PMF X) (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (ω : Ω) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hvisit : ∀ k, xProc (τ k) ω = x ∧ uProc (τ k) ω = u)
    (hzero : ∀ t, t ∉ Set.range τ → α t x u ω = 0) (k : ℕ) :
    indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u (τ k) ω =
      sgdIter (fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (c x u)
        (fun m ↦ (1 / 2 : ℝ) * α (τ m) x u ω)
        (fun m ω' ↦ μProc (τ m) ω') (θ₀ x u) k ω := by
  have hidle : ∀ t, t ∉ Set.range τ →
      indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u (t + 1) ω =
        indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u t ω := fun t ht ↦ by
    simp [indLearnThetaIter_succ, hzero t ht]
  obtain ⟨h0, hstep⟩ := const_on_Ioo_visit
    (vSeq := fun t ↦ indLearnThetaIter Φ c α xProc uProc μProc θ₀ x u t ω) hτ hidle
  induction k with
  | zero =>
    rw [h0 (τ 0) le_rfl, indLearnThetaIter_zero, sgdIter_zero]
  | succ k ih =>
    have hlt : τ k + 1 ≤ τ (k + 1) := hτ (Nat.lt_succ_self k)
    rw [hstep k (τ (k + 1)) hlt le_rfl, indLearnThetaIter_succ, (hvisit k).1, (hvisit k).2,
      ih, sgdIter_succ]
    exact visit_step_eq _ _ _ _ _

/-- **Visit-time subsampling identity for `indLearnQIter`** (Corollary 2.1 proof,
TeX L911--915): at visit times `τ k`, `Q^j_{τ k}(x, u)` equals `sgdIter` driven by
`k ↦ (μ_{τ k}, X_{τ k + 1})` with step size `(1 / 2) * α_{τ k}(x, u)`. -/
theorem indLearnQIter_visit_eq_sgdIter {Ω X U : Type*} {d : ℕ}
    (Φ : X → U → PMF X → Fin d → ℝ) (α : ℕ → X → U → Ω → ℝ)
    (xNextProc : ℕ → Ω → X) (μProc : ℕ → Ω → PMF X)
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) (j : X) (ω : Ω) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hzero : ∀ t, t ∉ Set.range τ → α t x u ω = 0) (k : ℕ) :
    indLearnQIter Φ α xNextProc μProc Q₀ x u j (τ k) ω =
      sgdIter (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1))
        (fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
        (fun m ↦ (1 / 2 : ℝ) * α (τ m) x u ω)
        (fun m ω' ↦ (μProc (τ m) ω', xNextProc (τ m) ω')) (Q₀ x u j) k ω := by
  have hidle : ∀ t, t ∉ Set.range τ →
      indLearnQIter Φ α xNextProc μProc Q₀ x u j (t + 1) ω =
        indLearnQIter Φ α xNextProc μProc Q₀ x u j t ω := fun t ht ↦ by
    simp [indLearnQIter_succ, hzero t ht]
  obtain ⟨h0, hstep⟩ := const_on_Ioo_visit
    (vSeq := fun t ↦ indLearnQIter Φ α xNextProc μProc Q₀ x u j t ω) hτ hidle
  induction k with
  | zero =>
    rw [h0 (τ 0) le_rfl, indLearnQIter_zero, sgdIter_zero]
  | succ k ih =>
    have hlt : τ k + 1 ≤ τ (k + 1) := hτ (Nat.lt_succ_self k)
    rw [hstep k (τ (k + 1)) hlt le_rfl, indLearnQIter_succ, ih, sgdIter_succ]
    exact visit_step_eq _ _ _ _ _

/-- Full-time convergence from visit-time convergence: if `vSeq` is constant outside a strictly
monotone sequence `τ` and `k ↦ vSeq (τ k)` converges to `L`, then `t ↦ vSeq t` converges to `L`. -/
theorem tendsto_of_visit_tendsto {E : Type*} [TopologicalSpace E] {vSeq : ℕ → E} {τ : ℕ → ℕ}
    {L : E} (hτ : StrictMono τ) (hconst : ∀ t, t ∉ Set.range τ → vSeq (t + 1) = vSeq t)
    (hlim : Tendsto (fun k ↦ vSeq (τ k)) atTop (𝓝 L)) :
    Tendsto vSeq atTop (𝓝 L) := by
  obtain ⟨_, hstep⟩ := const_on_Ioo_visit hτ hconst
  rw [tendsto_atTop'] at hlim ⊢
  intro U hU
  obtain ⟨K, hK⟩ := hlim U hU
  have hK_le_τK : K ≤ τ K := hτ.id_le K
  refine ⟨τ K + 1, fun t ht ↦ ?_⟩
  let S : Finset ℕ := (Finset.range (t + 1)).filter (fun k ↦ τ k < t)
  have hK_mem : K ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hS_ne : S.Nonempty := ⟨K, hK_mem⟩
  let kMax := S.max' hS_ne
  have hk_mem : kMax ∈ S := Finset.max'_mem S hS_ne
  have hk_lt : τ kMax < t := (Finset.mem_filter.mp hk_mem).2
  have hk_succ_ge : t ≤ τ (kMax + 1) := by
    by_contra hgt
    push Not at hgt
    have hk1_le : kMax + 1 ≤ τ (kMax + 1) := hτ.id_le (kMax + 1)
    have hmem2 : kMax + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
    have hle_max : kMax + 1 ≤ kMax := Finset.le_max' S (kMax + 1) hmem2
    omega
  have hK_le : K ≤ kMax := Finset.le_max' S K hK_mem
  have hval1 : vSeq t = vSeq (τ kMax + 1) := hstep kMax t hk_lt hk_succ_ge
  have hval2 : vSeq (τ (kMax + 1)) = vSeq (τ kMax + 1) :=
    hstep kMax (τ (kMax + 1)) (hτ (Nat.lt_succ_self kMax)) le_rfl
  rw [hval1, ← hval2]
  exact hK (kMax + 1) (by omega)

/-- Summability equivalence between full-time step sizes vanishing outside `Set.range τ` and
visit-time step sizes `k ↦ α (τ k)`. -/
theorem summable_iff_summable_visit {α : ℕ → ℝ} {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hzero : ∀ t, t ∉ Set.range τ → α t = 0) :
    Summable α ↔ Summable (fun k ↦ α (τ k)) := by
  have hinj : Function.Injective τ := hτ.injective
  simpa only [Function.comp_def] using
    (hinj.summable_iff (f := α) fun t ht ↦ hzero t ht).symm

/-- Square-summability equivalence between full-time step sizes vanishing outside `Set.range τ`
and visit-time step sizes `k ↦ α (τ k) ^ 2`. -/
theorem summable_sq_iff_summable_visit_sq {α : ℕ → ℝ} {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hzero : ∀ t, t ∉ Set.range τ → α t = 0) :
    Summable (fun t ↦ α t ^ 2) ↔ Summable (fun k ↦ α (τ k) ^ 2) :=
  summable_iff_summable_visit hτ fun t ht ↦ by simp [hzero t ht]

/-- Marginalizing `sgdPopLoss` for a state-only target `(s, _) ↦ f s` over
`P_x ⊗ₘ pmfTargetKernel K` recovers `sgdPopLoss` on `P_x`. -/
theorem sgdPopLoss_fst_compProd_pmfTargetKernel {S X : Type*} [MeasurableSpace S] [Finite X]
    [MeasurableSpace X] {P_x : Measure S} [IsFiniteMeasure P_x] {d : ℕ}
    {φ : S → Fin d → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ s k, |φ s k| ≤ 1)
    {f : S → ℝ} {M_f : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ s, |f s| ≤ M_f)
    {K : S → PMF X} (hK_meas : ∀ j : X, Measurable (fun s ↦ (K s j).toReal))
    (v : EuclideanSpace ℝ (Fin d)) :
    sgdPopLoss (fun p : S × X ↦ WithLp.toLp 2 (φ p.1)) (fun p ↦ f p.1)
        (P_x ⊗ₘ pmfTargetKernel K) v =
      sgdPopLoss (fun s ↦ WithLp.toLp 2 (φ s)) f P_x v := by
  have : IsMarkovKernel (pmfTargetKernel K) := isMarkovKernel_pmfTargetKernel hK_meas
  have hkP : Measurable (fun p : S × X ↦ WithLp.toLp 2 (φ p.1)) :=
    (measurable_toLp_of_measurable hφ_meas).comp measurable_fst
  have hfP : Measurable (fun p : S × X ↦ f p.1) := hf_meas.comp measurable_fst
  have hint : Integrable (fun p : S × X ↦
      sgdQuadLoss (fun p : S × X ↦ WithLp.toLp 2 (φ p.1)) (fun p ↦ f p.1) p v)
      (P_x ⊗ₘ pmfTargetKernel K) :=
    integrable_sgdQuadLoss (P_x ⊗ₘ pmfTargetKernel K) hkP hfP
      (fun p ↦ norm_toLp_le_sqrt_d hφ_bdd p.1) (fun p ↦ hf_bdd p.1) v
  rw [sgdPopLoss_def, sgdPopLoss_def, Measure.integral_compProd hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [sgdQuadLoss_apply]
  rw [pmfTargetKernel_apply hK_meas s, integral_const, probReal_univ, one_smul]

lemma sgdIter_congr_at {S₁ S₂ Ω : Type*} {d : ℕ}
    {k₁ : S₁ → EuclideanSpace ℝ (Fin d)} {k₂ : S₂ → EuclideanSpace ℝ (Fin d)}
    {h₁ : S₁ → ℝ} {h₂ : S₂ → ℝ} {α₁ α₂ : ℕ → ℝ} {X₁ : ℕ → Ω → S₁} {X₂ : ℕ → Ω → S₂}
    {v₀ : EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hk : ∀ m, k₁ (X₁ m ω) = k₂ (X₂ m ω)) (hh : ∀ m, h₁ (X₁ m ω) = h₂ (X₂ m ω))
    (hα : ∀ m, α₁ m = α₂ m) (t : ℕ) :
    sgdIter k₁ h₁ α₁ X₁ v₀ t ω = sgdIter k₂ h₂ α₂ X₂ v₀ t ω := by
  induction t with
  | zero => rw [sgdIter_zero, sgdIter_zero]
  | succ t ih => simp only [sgdIter_succ, ih, hk t, hh t, hα t]

lemma sgdPopLoss_map_eq {Z S : Type*} [MeasurableSpace Z] [MeasurableSpace S]
    {μZ : Measure Z} {μS : Measure S} {q : Z → S} (hq : Measurable q) (hmap : μZ.map q = μS)
    {d : ℕ} {kS : S → EuclideanSpace ℝ (Fin d)} (hkS : Measurable kS) {g : S → ℝ}
    (hg : Measurable g) (v : EuclideanSpace ℝ (Fin d)) :
    sgdPopLoss (fun z ↦ kS (q z)) (fun z ↦ g (q z)) μZ v = sgdPopLoss kS g μS v := by
  have hquad : Measurable (fun p : S ↦ sgdQuadLoss kS g p v) := by
    simp_rw [sgdQuadLoss_apply]
    exact ((measurable_inner_const hkS v).sub hg).pow_const 2
  rw [sgdPopLoss_def, sgdPopLoss_def, ← hmap,
    integral_map hq.aemeasurable hquad.aestronglyMeasurable]
  simp only [sgdQuadLoss_apply]

private lemma visitStepSize_nonneg {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z} {β : ℕ → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (t : ℕ) (ω : Ω) :
    0 ≤ visitStepSize Z_proc A β t ω := by
  rw [visitStepSize_def]
  split_ifs
  · exact hβ _
  · exact le_rfl

private lemma visitStepSize_eq_zero_of_notMem {Ω Z : Type*} {Z_proc : ℕ → Ω → Z} {A : Set Z}
    {β : ℕ → ℝ} {t : ℕ} {ω : Ω} (ht : Z_proc t ω ∉ A) :
    visitStepSize Z_proc A β t ω = 0 := by
  classical
  rw [visitStepSize_def]
  split_ifs
  rfl

private lemma half_step_conds {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|)) :
    let βH := fun k ↦ (1 / 2 : ℝ) * β k
    (∀ k, 0 ≤ βH k) ∧ ¬ Summable βH ∧ Summable (fun k ↦ βH k ^ 2) ∧
      Summable (fun k ↦ |βH (k + 1) - βH k|) := by
  refine ⟨fun k ↦ mul_nonneg (by norm_num) (hβ_nn k), fun h ↦ hβ_nsum ?_, ?_, ?_⟩
  · simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using h.mul_left 2
  · simpa only [mul_pow] using hβ_sq.mul_left ((1 / 2 : ℝ) ^ 2)
  · simpa only [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] using
      hβ_bv.mul_left (1 / 2 : ℝ)

private lemma pos_expected_gamma_of_lintegral_mul_pos {W X U : Type*} [MeasurableSpace W]
    (P_w : Measure W) [IsFiniteMeasure P_w] (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {x : X} {u : U} (μStar : PMF X) (xStar : X)
    (hγ_meas : Measurable (fun w : W ↦ (γ w x u).toReal))
    (hfrom_x : 0 < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      γ w x u * T x u μStar xStar ∂P_w) :
    0 < ∫ w, (γ w x u).toReal ∂P_w := by
  by_contra hnot
  have h0 : ∫ w, (γ w x u).toReal ∂P_w = 0 :=
    le_antisymm (not_lt.mp hnot) (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  have hint : Integrable (fun w ↦ (γ w x u).toReal) P_w :=
    Integrable.of_bound hγ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top ((γ w x).coe_le_one u))
  have hae : (fun w ↦ (γ w x u).toReal) =ᵐ[P_w] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hint).mp h0
  have hae_e : ∀ᵐ w ∂P_w, γ w x u * T x u μStar xStar = 0 :=
    hae.mono fun w hw ↦ by
      have hgw : γ w x u = 0 := by
        by_contra hne0
        exact (ENNReal.toReal_pos hne0 ((γ w x).apply_ne_top u)).ne' hw
      simp [hgw]
  have hl0 : (∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      γ w x u * T x u μStar xStar ∂P_w) = 0 := by
    have hae_res : ∀ᵐ w ∂(P_w.restrict {w | meanFieldStep T μStar (γ w) = μStar}),
        γ w x u * T x u μStar xStar = 0 := ae_restrict_of_ae hae_e
    rw [lintegral_congr_ae hae_res, lintegral_zero]
  rw [hl0] at hfrom_x
  exact lt_irrefl 0 hfrom_x

/-- **Corollary 2.1 (`\label{sgd_inf}`) — Infinite-Population Independent Learning Convergence**:
given an invariant common-noise exploration measure `P` with `0 < ∫ ν, (ν x).toReal ∂P` and
positive exploration weight `0 < ∫ w, (γ w x u).toReal ∂P_w` (`\label{pos_expo}`), a coupled
exploration trajectory `Z_proc` with law `markovChainLaw μ₀ (infExploreCoupledKernel mPMF P_w T γ)`
whose `(x, u)`-watched return-time kernel `returnKernel` is uniformly geometrically ergodic, and
visit-count Robbins–Monro bounded-variation step sizes `α t x u = visitStepSize Z_proc A β t`,
the online independent learning updates `indLearnThetaIter` (`\label{ind_learn1}`) and
`indLearnQIter` (`\label{ind_learn2}`) satisfy `α t x u = 0` off `{X_t = x, U_t = u}`,
`∑_t α_t(x, u) = ∞`, `∑_t α_t(x, u)^2 < ∞` a.s., and their `L^2(trainedMeasureInf P x)`
losses converge almost surely as `t → ∞` to the global minima over `trainedMeasureInf P x`. -/
theorem corollary_sgd_inf {Ω W X U : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {mPMF : MeasurableSpace (PMF X)}
    [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P_prob : Measure Ω} (P_w : Measure W) [IsProbabilityMeasure P_w]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hP_inv : (commonNoiseMfKernel mPMF T P_w γ).Invariant P)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    {d : ℕ} {x : X} {u : U}
    (hx_pos : 0 < ∫ ν, (ν x).toReal ∂P)
    (hexp : 0 < ∫ w, (γ w x u).toReal ∂P_w)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    {μ₀ : Measure (PMF X × X × U × X × PMF X)} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → PMF X × X × U × X × PMF X}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : @HasLaw _ _ _ _ (fun ω t ↦ Z_proc t ω)
      (@markovChainLaw _ _ μ₀ (infExploreCoupledKernel mPMF P_w T γ)
        (isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas)) P_prob)
    {L : ℕ} (hL : 0 < L) {δ_hit K_erg ρ : ℝ} (hδ_hit : 0 < δ_hit) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA_lb :
      let κ := infExploreCoupledKernel mPMF P_w T γ
      let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
      ∀ z, ENNReal.ofReal δ_hit ≤ ((κ ^ L) z) A)
    (herg :
      let κ := infExploreCoupledKernel mPMF P_w T γ
      let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
      let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
      have hA : MeasurableSet A :=
        ((measurableSet_singleton x).preimage measurable_snd.fst).inter
          ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
      ∀ (k : ℕ) (z : PMF X × X × U × X × PMF X),
        tvDist (((returnKernel κ hA) ^ k) z) (condProbMeasure πStat A) ≤ K_erg * ρ ^ k)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_x := trainedMeasureInf P x
    let kFeat := fun μ : PMF X ↦ WithLp.toLp 2 (Φ x u μ)
    let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
    ∃ (θStar : Fin d → ℝ) (QStar : Fin d → X → ℝ),
      IsL2Minimizer P_x (Φ x u) (c x u) θStar ∧
      (∀ j : X, IsL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) (fun r ↦ QStar r j)) ∧
      (∀ᵐ ω ∂P_prob,
        (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
        ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
        Tendsto (fun t ↦ sgdPopLoss kFeat (c x u) P_x
          (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω))
          atTop (𝓝 (sgdPopLoss kFeat (c x u) P_x (WithLp.toLp 2 θStar)))) ∧
      (∀ j : X, ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x
          (indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω))
          atTop (𝓝 (sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x
            (WithLp.toLp 2 (fun r ↦ QStar r j))))) := by
  intro P_x kFeat A α
  let κ := infExploreCoupledKernel mPMF P_w T γ
  let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
  have hA : MeasurableSet A :=
    ((measurableSet_singleton x).preimage measurable_snd.fst).inter
      ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
  have : IsMarkovKernel κ := isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas
  have : IsProbabilityMeasure πStat :=
    isProbabilityMeasure_infCoupledStationaryMeasure P_w T γ hm_eval hF hγ_meas hT_meas
  have hπStat_inv : κ.Invariant πStat :=
    invariant_infExploreCoupledKernel P_w T γ hP_inv hm_eval hF hγ_meas hT_meas
  have : IsProbabilityMeasure P_x := isProbabilityMeasure_trainedMeasureInf (hm_eval x) hx_pos
  have : IsMarkovKernel (pmfTargetKernel (T x u)) := isMarkovKernel_pmfTargetKernel (hT_meas x u)
  obtain ⟨_, hπStatA_pos, hprob_cond, hcond_map⟩ :=
    condProbMeasure_infCoupledStationaryMeasure_map P_w T γ hm_eval hF hγ_meas hT_meas hx_pos hexp
  have : IsMarkovKernel (returnKernel κ hA) := isMarkovKernel_returnKernel_of_pow hA hL hδ_hit hA_lb
  obtain ⟨_, hret_inv⟩ := invariant_returnKernel_of_pow hπStat_inv hA hπStatA_pos hL hδ_hit hA_lb
  let τ : ℕ → Ω → ℕ := visitTimeSet Z_proc A
  let S_proc : ℕ → Ω → PMF X × X × U × X × PMF X := fun k ω ↦ Z_proc (τ k ω) ω
  obtain ⟨hprob_μ0A, hS_meas, hS_law, hae_visit⟩ :=
    returnKernel_hasLaw_subsampled hZ_meas hZ_law hA hL hδ_hit hA_lb
  obtain ⟨hβH_nn, hβH_nsum, hβH_sq, hβH_bv⟩ := half_step_conds hβ_nn hβ_nsum hβ_sq hβ_bv
  let βH : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * β k
  let q : PMF X × X × U × X × PMF X → PMF X × X := fun z ↦ (z.1, z.2.2.2.1)
  have hq_meas : Measurable q := measurable_fst.prodMk measurable_snd.snd.snd.fst
  let kJoint : (PMF X × X × U × X × PMF X) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (Φ x u z.1)
  have hkJoint_meas : Measurable kJoint :=
    (measurable_toLp_of_measurable hΦ_meas).comp measurable_fst
  have hkJoint_bdd : ∀ z, ‖kJoint z‖ ≤ Real.sqrt d := fun z ↦ norm_toLp_le_sqrt_d hΦ_bdd z.1
  have hcJoint_meas : Measurable (fun z : PMF X × X × U × X × PMF X ↦ c x u z.1) :=
    hc_meas.comp measurable_fst
  have hcost_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      sgdPopLoss kJoint (fun z ↦ c x u z.1)
          (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
            {z | z.2.1 = x ∧ z.2.2.1 = u}) v =
        sgdPopLoss kFeat (c x u) P_x v := fun v ↦ by
    calc sgdPopLoss kJoint (fun z ↦ c x u z.1)
            (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
              {z | z.2.1 = x ∧ z.2.2.1 = u}) v
        = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (fun p ↦ c x u p.1)
            (trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)) v :=
          sgdPopLoss_map_eq hq_meas hcond_map
            ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
            (hc_meas.comp measurable_fst) v
      _ = sgdPopLoss kFeat (c x u) P_x v :=
          sgdPopLoss_fst_compProd_pmfTargetKernel hΦ_meas hΦ_bdd hc_meas hc_bdd (hT_meas x u) v
  obtain ⟨vθ, hvθ_min, hvθ_conv, _⟩ :=
    prop_sgd_convergence hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hcJoint_meas
      hkJoint_bdd (fun z ↦ hc_bdd z.1) hβH_nn hβH_nsum hβH_sq hβH_bv (θ₀ x u)
  simp_rw [hcost_eq] at hvθ_min hvθ_conv
  have hθ_ae : ∀ᵐ ω ∂P_prob,
      (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
      ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
      Tendsto (fun t ↦ sgdPopLoss kFeat (c x u) P_x
        (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω))
        atTop (𝓝 (sgdPopLoss kFeat (c x u) P_x vθ)) := by
    filter_upwards [hae_visit, hvθ_conv] with ω hvis hconv
    rcases hvis with ⟨hτ_mono, hmemA, hstep⟩
    obtain ⟨hstep_visit, hstep_zero⟩ := hstep β
    have hstep_visit' : ∀ k, α (visitTimeSet Z_proc A k ω) x u ω = β k := fun k ↦ by
      dsimp only [α, A]; exact hstep_visit k
    have hstep_zero' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
      dsimp only [α, A, τ] at ht ⊢; exact hstep_zero t ht
    have hα_zero_not : ∀ t, Z_proc t ω ∉ A → α t x u ω = 0 := fun t ht ↦
      visitStepSize_eq_zero_of_notMem ht
    have hα_nsum : ¬ Summable (fun t ↦ α t x u ω) :=
      (summable_iff_summable_visit hτ_mono hstep_zero).not.mpr (by
        simpa only [hstep_visit] using hβ_nsum)
    have hα_sq : Summable (fun t ↦ α t x u ω ^ 2) :=
      (summable_sq_iff_summable_visit_sq hτ_mono hstep_zero).mpr (by
        simpa only [hstep_visit] using hβ_sq)
    let θSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
      indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
        (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω
    have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) →
        sgdPopLoss kFeat (c x u) P_x (θSeq (t + 1)) = sgdPopLoss kFeat (c x u) P_x (θSeq t) :=
      fun t ht ↦ by
        have hθ_eq : θSeq (t + 1) = θSeq t := by
          dsimp only [θSeq]
          simp [indLearnThetaIter_succ, hstep_zero' t ht]
        rw [hθ_eq]
    have hvisit_eq : ∀ k, indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u
            (visitTimeSet Z_proc A k ω) ω =
        sgdIter kJoint (fun z ↦ c x u z.1) (fun k ↦ (1 / 2 : ℝ) * β k)
          (fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω) (θ₀ x u) k ω := by
      intro k
      rw [indLearnThetaIter_visit_eq_sgdIter Φ c α _ _ _ θ₀ x u ω hτ_mono
        (fun m ↦ hmemA m) hstep_zero' k]
      exact sgdIter_congr_at
        (k₁ := fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (k₂ := kJoint)
        (h₁ := c x u) (h₂ := fun z ↦ c x u z.1)
        (α₁ := fun m ↦ (1 / 2 : ℝ) * α (visitTimeSet Z_proc A m ω) x u ω)
        (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
        (X₁ := fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1)
        (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω)
        (v₀ := θ₀ x u) (ω := ω)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_visit' m)) k
    refine ⟨fun t ↦ visitStepSize_nonneg hβ_nn t ω, hα_zero_not, hα_nsum, hα_sq,
      tendsto_of_visit_tendsto hτ_mono hconst ?_⟩
    simpa only [hvisit_eq] using hconv
  have hQ_res : ∀ j : X, ∃ qStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp ∧
      ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x
          (indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω))
          atTop (𝓝 (sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x qStar)) := by
    intro j
    have hh_meas : Measurable
        (fun z : PMF X × X × U × X × PMF X ↦
          Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1) :=
      (measurable_const.indicator (measurableSet_singleton j)).comp measurable_snd.snd.snd.fst
    obtain ⟨qStar, hq_min, hq_conv, _⟩ :=
      prop_sgd_convergence hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hh_meas hkJoint_bdd
        (fun z ↦ abs_indicator_singleton_one_le j z.2.2.2.1)
        hβH_nn hβH_nsum hβH_sq hβH_bv (Q₀ x u j)
    let Vj : ℝ := ∫ μ, (T x u μ j).toReal * (1 - (T x u μ j).toReal) ∂P_x
    have hj_eq : ∀ v : EuclideanSpace ℝ (Fin d),
        sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
            (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
              {z | z.2.1 = x ∧ z.2.2.1 = u}) v =
          sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x v + Vj := fun v ↦ by
      calc sgdPopLoss kJoint
              (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
              (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
                {z | z.2.1 = x ∧ z.2.2.1 = u}) v
          = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1))
              (fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
              (trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)) v :=
            sgdPopLoss_map_eq hq_meas hcond_map
              ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
              ((measurable_const.indicator (measurableSet_singleton j)).comp measurable_snd) v
        _ = sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x v + Vj :=
            sgdPopLoss_indicator_compProd_eq hΦ_meas hΦ_bdd (hT_meas x u) j v
    have hq_l2 : IsL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp := by
      refine (forall_sgdPopLoss_le_iff_isL2Minimizer P_x (Φ x u) _ qStar).mp fun v ↦ ?_
      have hmin := hq_min v
      rw [hj_eq qStar, hj_eq v, add_le_add_iff_right] at hmin
      exact hmin
    refine ⟨qStar, hq_l2, ?_⟩
    filter_upwards [hae_visit, hq_conv] with ω hvis hconv
    rcases hvis with ⟨hτ_mono, _, hstep⟩
    obtain ⟨hstep_visit, hstep_zero⟩ := hstep β
    have hstep_visit' : ∀ k, α (visitTimeSet Z_proc A k ω) x u ω = β k := fun k ↦ by
      dsimp only [α, A]; exact hstep_visit k
    have hstep_zero' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
      dsimp only [α, A, τ] at ht ⊢; exact hstep_zero t ht
    let qSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
      indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
        (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω
    have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) →
        sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x (qSeq (t + 1)) =
          sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x (qSeq t) := fun t ht ↦ by
      have hq_eq : qSeq (t + 1) = qSeq t := by
        dsimp only [qSeq]
        simp [indLearnQIter_succ, hstep_zero' t ht]
      rw [hq_eq]
    have hvisit_eq : ∀ k, indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
          (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j (visitTimeSet Z_proc A k ω) ω =
        sgdIter kJoint
          (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
          (fun k ↦ (1 / 2 : ℝ) * β k)
          (fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω) (Q₀ x u j) k ω := by
      intro k
      rw [indLearnQIter_visit_eq_sgdIter Φ α _ _ Q₀ x u j ω hτ_mono hstep_zero' k]
      exact sgdIter_congr_at
        (k₁ := fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (k₂ := kJoint)
        (h₁ := fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
        (h₂ := fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
        (α₁ := fun m ↦ (1 / 2 : ℝ) * α (visitTimeSet Z_proc A m ω) x u ω)
        (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
        (X₁ := fun m ω' ↦
          ((Z_proc (visitTimeSet Z_proc A m ω) ω').1,
            (Z_proc (visitTimeSet Z_proc A m ω) ω').2.2.2.1))
        (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω)
        (v₀ := Q₀ x u j) (ω := ω)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_visit' m)) k
    refine tendsto_of_visit_tendsto hτ_mono hconst ?_
    have hsub := hconv.sub (tendsto_const_nhds (x := Vj))
    have hfn : (fun k ↦ sgdPopLoss kJoint
          (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
          (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
            {z | z.2.1 = x ∧ z.2.2.1 = u})
          (indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j (visitTimeSet Z_proc A k ω) ω) - Vj) =
        fun k ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x
          (indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j (visitTimeSet Z_proc A k ω) ω) := by
      funext k; exact (eq_sub_of_add_eq (hj_eq _).symm).symm
    have hpt : sgdPopLoss kJoint
          (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
          (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
            {z | z.2.1 = x ∧ z.2.2.1 = u}) qStar - Vj =
        sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x qStar :=
      (eq_sub_of_add_eq (hj_eq qStar).symm).symm
    simp_rw [← hvisit_eq] at hsub
    rwa [hfn, hpt] at hsub
  refine ⟨vθ.ofLp, fun r j ↦ (hQ_res j).choose.ofLp r,
    (forall_sgdPopLoss_le_iff_isL2Minimizer P_x (Φ x u) (c x u) vθ).mp hvθ_min,
    fun j ↦ (hQ_res j).choose_spec.1,
    by simpa only [WithLp.toLp_ofLp] using hθ_ae,
    fun j ↦ by simpa only [WithLp.toLp_ofLp] using (hQ_res j).choose_spec.2⟩

/-- **Corollary 2.1 under positive-definite Gram matrix (`0 < minGramEigenvalue`)**: the
`L^2(trainedMeasureInf P x)` minimizers `θStar` and `QStar` are unique, and the online
independent-learning iterates `indLearnThetaIter` and `indLearnQIter` themselves converge almost
surely as `t → ∞` (`θ_t(x, u) → θStar` and `Q^j_t(x, u) → Q^{*, j}(x, u)` a.s.). -/
theorem corollary_sgd_inf_posDef {Ω W X U : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {mPMF : MeasurableSpace (PMF X)}
    [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P_prob : Measure Ω} (P_w : Measure W) [IsProbabilityMeasure P_w]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hP_inv : (commonNoiseMfKernel mPMF T P_w γ).Invariant P)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    {d : ℕ} (hd : 0 < d) {x : X} {u : U}
    (hx_pos : 0 < ∫ ν, (ν x).toReal ∂P)
    (hexp : 0 < ∫ w, (γ w x u).toReal ∂P_w)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    (hlam : 0 < minGramEigenvalue (trainedMeasureInf P x) hd (Φ x u))
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    {μ₀ : Measure (PMF X × X × U × X × PMF X)} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → PMF X × X × U × X × PMF X}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : @HasLaw _ _ _ _ (fun ω t ↦ Z_proc t ω)
      (@markovChainLaw _ _ μ₀ (infExploreCoupledKernel mPMF P_w T γ)
        (isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas)) P_prob)
    {L : ℕ} (hL : 0 < L) {δ_hit K_erg ρ : ℝ} (hδ_hit : 0 < δ_hit) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA_lb :
      let κ := infExploreCoupledKernel mPMF P_w T γ
      let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
      ∀ z, ENNReal.ofReal δ_hit ≤ ((κ ^ L) z) A)
    (herg :
      let κ := infExploreCoupledKernel mPMF P_w T γ
      let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
      let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
      have hA : MeasurableSet A :=
        ((measurableSet_singleton x).preimage measurable_snd.fst).inter
          ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
      ∀ (k : ℕ) (z : PMF X × X × U × X × PMF X),
        tvDist (((returnKernel κ hA) ^ k) z) (condProbMeasure πStat A) ≤ K_erg * ρ ^ k)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_x := trainedMeasureInf P x
    let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
    (∃! θStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_x (Φ x u) (c x u) θStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
          ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
          Tendsto (fun t ↦ indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω)
            atTop (𝓝 θStar)) ∧
    (∀ j : X, ∃! qStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          Tendsto (fun t ↦ indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω)
            atTop (𝓝 qStar)) := by
  intro P_x A α
  let κ := infExploreCoupledKernel mPMF P_w T γ
  let πStat := infCoupledStationaryMeasure mPMF P_w T γ P
  have hA : MeasurableSet A :=
    ((measurableSet_singleton x).preimage measurable_snd.fst).inter
      ((measurableSet_singleton u).preimage measurable_snd.snd.fst)
  have : IsMarkovKernel κ := isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas
  have : IsProbabilityMeasure πStat :=
    isProbabilityMeasure_infCoupledStationaryMeasure P_w T γ hm_eval hF hγ_meas hT_meas
  have hπStat_inv : κ.Invariant πStat :=
    invariant_infExploreCoupledKernel P_w T γ hP_inv hm_eval hF hγ_meas hT_meas
  have : IsProbabilityMeasure P_x := isProbabilityMeasure_trainedMeasureInf (hm_eval x) hx_pos
  have : IsMarkovKernel (pmfTargetKernel (T x u)) := isMarkovKernel_pmfTargetKernel (hT_meas x u)
  obtain ⟨_, hπStatA_pos, hprob_cond, hcond_map⟩ :=
    condProbMeasure_infCoupledStationaryMeasure_map P_w T γ hm_eval hF hγ_meas hT_meas hx_pos hexp
  have : IsMarkovKernel (returnKernel κ hA) := isMarkovKernel_returnKernel_of_pow hA hL hδ_hit hA_lb
  obtain ⟨_, hret_inv⟩ := invariant_returnKernel_of_pow hπStat_inv hA hπStatA_pos hL hδ_hit hA_lb
  let τ : ℕ → Ω → ℕ := visitTimeSet Z_proc A
  let S_proc : ℕ → Ω → PMF X × X × U × X × PMF X := fun k ω ↦ Z_proc (τ k ω) ω
  obtain ⟨hprob_μ0A, hS_meas, hS_law, hae_visit⟩ :=
    returnKernel_hasLaw_subsampled hZ_meas hZ_law hA hL hδ_hit hA_lb
  obtain ⟨hβH_nn, hβH_nsum, hβH_sq, hβH_bv⟩ := half_step_conds hβ_nn hβ_nsum hβ_sq hβ_bv
  let βH : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * β k
  let q : PMF X × X × U × X × PMF X → PMF X × X := fun z ↦ (z.1, z.2.2.2.1)
  have hq_meas : Measurable q := measurable_fst.prodMk measurable_snd.snd.snd.fst
  let kJoint : (PMF X × X × U × X × PMF X) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (Φ x u z.1)
  have hkJoint_meas : Measurable kJoint :=
    (measurable_toLp_of_measurable hΦ_meas).comp measurable_fst
  have hkJoint_bdd : ∀ z, ‖kJoint z‖ ≤ Real.sqrt d := fun z ↦ norm_toLp_le_sqrt_d hΦ_bdd z.1
  have hcJoint_meas : Measurable (fun z : PMF X × X × U × X × PMF X ↦ c x u z.1) :=
    hc_meas.comp measurable_fst
  have hφ_int : ∀ r s : Fin d, Integrable (fun μ ↦ Φ x u μ r * Φ x u μ s) P_x :=
    integrable_feature_mul hΦ_meas hΦ_bdd
  have hpd_joint : ∀ w : EuclideanSpace ℝ (Fin d),
      minGramEigenvalue P_x hd (Φ x u) * ‖w‖ ^ 2 ≤
        ∫ z : PMF X × X × U × X × PMF X, ⟪kJoint z, w⟫_ℝ ^ 2 ∂(condProbMeasure πStat A) := by
    intro w
    have hsq_m : Measurable (fun p : PMF X × X ↦ ⟪WithLp.toLp 2 (Φ x u p.1), w⟫_ℝ ^ 2) :=
      (measurable_inner_const ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
        w).pow_const 2
    have hint_eq : (∫ z : PMF X × X × U × X × PMF X,
          ⟪kJoint z, w⟫_ℝ ^ 2 ∂(condProbMeasure πStat A)) =
        ∫ p : PMF X × X, ⟪WithLp.toLp 2 (Φ x u p.1), w⟫_ℝ ^ 2
          ∂(trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)) := by
      rw [← hcond_map, integral_map hq_meas.aemeasurable hsq_m.aestronglyMeasurable]
    rw [hint_eq, integral_inner_sq_compProd_pmfTargetKernel (P_x := P_x) hΦ_meas hΦ_bdd
      (hT_meas x u) w]
    exact minGramEigenvalue_mul_norm_sq_le_integral_inner hd hφ_int w
  have hcost_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      sgdPopLoss kJoint (fun z ↦ c x u z.1)
          (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
            {z | z.2.1 = x ∧ z.2.2.1 = u}) v =
        sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (c x u) P_x v := fun v ↦ by
    calc sgdPopLoss kJoint (fun z ↦ c x u z.1)
            (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
              {z | z.2.1 = x ∧ z.2.2.1 = u}) v
        = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (fun p ↦ c x u p.1)
            (trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)) v :=
          sgdPopLoss_map_eq hq_meas hcond_map
            ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
            (hc_meas.comp measurable_fst) v
      _ = sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (c x u) P_x v :=
          sgdPopLoss_fst_compProd_pmfTargetKernel hΦ_meas hΦ_bdd hc_meas hc_bdd (hT_meas x u) v
  refine ⟨?_, fun j ↦ ?_⟩
  · obtain ⟨θStar, ⟨hmin, hconv⟩, huniq⟩ :=
      prop_sgd_convergence_of_posDef hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hcJoint_meas
        hkJoint_bdd (fun z ↦ hc_bdd z.1) hlam hpd_joint hβH_nn hβH_nsum hβH_sq hβH_bv (θ₀ x u)
    simp_rw [hcost_eq] at hmin
    have hθ_ae : ∀ᵐ ω ∂P_prob,
        (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
        ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
        Tendsto (fun t ↦ indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω)
          atTop (𝓝 θStar) := by
      filter_upwards [hae_visit, hconv] with ω hvis hω
      rcases hvis with ⟨hτ_mono, hmemA, hstep⟩
      obtain ⟨hstep_visit, hstep_zero⟩ := hstep β
      have hstep_visit' : ∀ k, α (visitTimeSet Z_proc A k ω) x u ω = β k := fun k ↦ by
        dsimp only [α, A]; exact hstep_visit k
      have hstep_zero' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
        dsimp only [α, A, τ] at ht ⊢; exact hstep_zero t ht
      let θSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
        indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
          (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω
      have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → θSeq (t + 1) = θSeq t := fun t ht ↦ by
        dsimp only [θSeq]
        simp [indLearnThetaIter_succ, hstep_zero' t ht]
      have hvisit_eq : ∀ k, indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u
              (visitTimeSet Z_proc A k ω) ω =
          sgdIter kJoint (fun z ↦ c x u z.1) (fun k ↦ (1 / 2 : ℝ) * β k)
            (fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω) (θ₀ x u) k ω := by
        intro k
        rw [indLearnThetaIter_visit_eq_sgdIter Φ c α _ _ _ θ₀ x u ω hτ_mono
          (fun m ↦ hmemA m) hstep_zero' k]
        exact sgdIter_congr_at
          (k₁ := fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (k₂ := kJoint)
          (h₁ := c x u) (h₂ := fun z ↦ c x u z.1)
          (α₁ := fun m ↦ (1 / 2 : ℝ) * α (visitTimeSet Z_proc A m ω) x u ω)
          (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
          (X₁ := fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1)
          (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω)
          (v₀ := θ₀ x u) (ω := ω)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_visit' m)) k
      refine ⟨fun t ↦ visitStepSize_nonneg hβ_nn t ω, fun _ ht ↦ visitStepSize_eq_zero_of_notMem ht,
        (summable_iff_summable_visit hτ_mono hstep_zero).not.mpr (by
          simpa only [hstep_visit] using hβ_nsum),
        (summable_sq_iff_summable_visit_sq hτ_mono hstep_zero).mpr (by
          simpa only [hstep_visit] using hβ_sq),
        tendsto_of_visit_tendsto hτ_mono hconst ?_⟩
      simpa only [hvisit_eq] using hω
    refine ⟨θStar,
      ⟨(forall_sgdPopLoss_le_iff_isL2Minimizer P_x (Φ x u) (c x u) θStar).mp hmin, hθ_ae⟩,
      fun θ' ⟨hθ'1, hθ'2⟩ ↦ huniq θ' ⟨fun v ↦ ?_, ?_⟩⟩
    · rw [hcost_eq, hcost_eq]
      exact (forall_sgdPopLoss_le_iff_isL2Minimizer P_x (Φ x u) (c x u) θ').mpr hθ'1 v
    · filter_upwards [hae_visit, hθ'2] with ω hvis ⟨_, _, _, _, hω⟩
      rcases hvis with ⟨hτ_mono, hmemA, hstep⟩
      obtain ⟨hstep_visit, hstep_zero⟩ := hstep β
      have hstep_visit' : ∀ k, α (visitTimeSet Z_proc A k ω) x u ω = β k := fun k ↦ by
        dsimp only [α, A]; exact hstep_visit k
      have hstep_zero' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
        dsimp only [α, A, τ] at ht ⊢; exact hstep_zero t ht
      have hsub := hω.comp hτ_mono.tendsto_atTop
      have hvisit_eq : ∀ k, indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u
              (visitTimeSet Z_proc A k ω) ω =
          sgdIter kJoint (fun z ↦ c x u z.1) (fun k ↦ (1 / 2 : ℝ) * β k)
            (fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω) (θ₀ x u) k ω := by
        intro k
        rw [indLearnThetaIter_visit_eq_sgdIter Φ c α _ _ _ θ₀ x u ω hτ_mono
          (fun m ↦ hmemA m) hstep_zero' k]
        exact sgdIter_congr_at
          (k₁ := fun μ ↦ WithLp.toLp 2 (Φ x u μ)) (k₂ := kJoint)
          (h₁ := c x u) (h₂ := fun z ↦ c x u z.1)
          (α₁ := fun m ↦ (1 / 2 : ℝ) * α (visitTimeSet Z_proc A m ω) x u ω)
          (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
          (X₁ := fun m ω' ↦ (Z_proc (visitTimeSet Z_proc A m ω) ω').1)
          (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω)
          (v₀ := θ₀ x u) (ω := ω)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_visit' m)) k
      simpa only [Function.comp_def, hvisit_eq] using hsub
  · have hh_meas : Measurable
        (fun z : PMF X × X × U × X × PMF X ↦
          Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1) :=
      (measurable_const.indicator (measurableSet_singleton j)).comp measurable_snd.snd.snd.fst
    obtain ⟨qStar, ⟨hmin, hconv⟩, huniq⟩ :=
      prop_sgd_convergence_of_posDef hS_meas hS_law hρ0 hρ1 herg hkJoint_meas hh_meas hkJoint_bdd
        (fun z ↦ abs_indicator_singleton_one_le j z.2.2.2.1)
        hlam hpd_joint hβH_nn hβH_nsum hβH_sq hβH_bv (Q₀ x u j)
    let Vj : ℝ := ∫ μ, (T x u μ j).toReal * (1 - (T x u μ j).toReal) ∂P_x
    have hj_eq : ∀ v : EuclideanSpace ℝ (Fin d),
        sgdPopLoss kJoint (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
            (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
              {z | z.2.1 = x ∧ z.2.2.1 = u}) v =
          sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ))
            (fun μ ↦ (T x u μ j).toReal) P_x v + Vj := fun v ↦ by
      calc sgdPopLoss kJoint
              (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
              (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
                {z | z.2.1 = x ∧ z.2.2.1 = u}) v
          = sgdPopLoss (fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1))
              (fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
              (trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)) v :=
            sgdPopLoss_map_eq hq_meas hcond_map
              ((measurable_toLp_of_measurable hΦ_meas).comp measurable_fst)
              ((measurable_const.indicator (measurableSet_singleton j)).comp measurable_snd) v
        _ = sgdPopLoss (fun μ ↦ WithLp.toLp 2 (Φ x u μ))
              (fun μ ↦ (T x u μ j).toReal) P_x v + Vj :=
            sgdPopLoss_indicator_compProd_eq hΦ_meas hΦ_bdd (hT_meas x u) j v
    have hiff : ∀ q : EuclideanSpace ℝ (Fin d),
        (∀ v : EuclideanSpace ℝ (Fin d),
          sgdPopLoss kJoint
              (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
              (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
                {z | z.2.1 = x ∧ z.2.2.1 = u}) q ≤
            sgdPopLoss kJoint
              (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
              (condProbMeasure (infCoupledStationaryMeasure mPMF P_w T γ P)
                {z | z.2.1 = x ∧ z.2.2.1 = u}) v) ↔
          IsL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) q.ofLp := fun q ↦ by
      refine Iff.trans ?_
        (forall_sgdPopLoss_le_iff_isL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) q)
      simp_rw [hj_eq, add_le_add_iff_right]
    have hQ_ae : ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
          (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω)
          atTop (𝓝 qStar) := by
      filter_upwards [hae_visit, hconv] with ω hvis hω
      rcases hvis with ⟨hτ_mono, _, hstep⟩
      obtain ⟨hstep_visit, hstep_zero⟩ := hstep β
      have hstep_visit' : ∀ k, α (visitTimeSet Z_proc A k ω) x u ω = β k := fun k ↦ by
        dsimp only [α, A]; exact hstep_visit k
      have hstep_zero' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
        dsimp only [α, A, τ] at ht ⊢; exact hstep_zero t ht
      let qSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
        indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
          (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω
      have hconst : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → qSeq (t + 1) = qSeq t := fun t ht ↦ by
        dsimp only [qSeq]
        simp [indLearnQIter_succ, hstep_zero' t ht]
      have hvisit_eq : ∀ k, indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j (visitTimeSet Z_proc A k ω) ω =
          sgdIter kJoint
            (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
            (fun k ↦ (1 / 2 : ℝ) * β k)
            (fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω) (Q₀ x u j) k ω := by
        intro k
        rw [indLearnQIter_visit_eq_sgdIter Φ α _ _ Q₀ x u j ω hτ_mono hstep_zero' k]
        exact sgdIter_congr_at
          (k₁ := fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (k₂ := kJoint)
          (h₁ := fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
          (h₂ := fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
          (α₁ := fun m ↦ (1 / 2 : ℝ) * α (visitTimeSet Z_proc A m ω) x u ω)
          (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
          (X₁ := fun m ω' ↦
            ((Z_proc (visitTimeSet Z_proc A m ω) ω').1,
              (Z_proc (visitTimeSet Z_proc A m ω) ω').2.2.2.1))
          (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω)
          (v₀ := Q₀ x u j) (ω := ω)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_visit' m)) k
      refine tendsto_of_visit_tendsto hτ_mono hconst ?_
      simpa only [hvisit_eq] using hω
    refine ⟨qStar, ⟨(hiff qStar).mp hmin, hQ_ae⟩, fun q' ⟨hq'1, hq'2⟩ ↦
      huniq q' ⟨(hiff q').mpr hq'1, ?_⟩⟩
    filter_upwards [hae_visit, hq'2] with ω hvis hω
    rcases hvis with ⟨hτ_mono, _, hstep⟩
    obtain ⟨hstep_visit, hstep_zero⟩ := hstep β
    have hstep_visit' : ∀ k, α (visitTimeSet Z_proc A k ω) x u ω = β k := fun k ↦ by
      dsimp only [α, A]; exact hstep_visit k
    have hstep_zero' : ∀ t, t ∉ Set.range (fun k ↦ τ k ω) → α t x u ω = 0 := fun t ht ↦ by
      dsimp only [α, A, τ] at ht ⊢; exact hstep_zero t ht
    have hsub := hω.comp hτ_mono.tendsto_atTop
    have hvisit_eq : ∀ k, indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
          (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j (visitTimeSet Z_proc A k ω) ω =
        sgdIter kJoint
          (fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
          (fun k ↦ (1 / 2 : ℝ) * β k)
          (fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω) (Q₀ x u j) k ω := by
      intro k
      rw [indLearnQIter_visit_eq_sgdIter Φ α _ _ Q₀ x u j ω hτ_mono hstep_zero' k]
      exact sgdIter_congr_at
        (k₁ := fun p : PMF X × X ↦ WithLp.toLp 2 (Φ x u p.1)) (k₂ := kJoint)
        (h₁ := fun p : PMF X × X ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) p.2)
        (h₂ := fun z ↦ Set.indicator ({j} : Set X) (fun _ ↦ (1 : ℝ)) z.2.2.2.1)
        (α₁ := fun m ↦ (1 / 2 : ℝ) * α (visitTimeSet Z_proc A m ω) x u ω)
        (α₂ := fun m ↦ (1 / 2 : ℝ) * β m)
        (X₁ := fun m ω' ↦
          ((Z_proc (visitTimeSet Z_proc A m ω) ω').1,
            (Z_proc (visitTimeSet Z_proc A m ω) ω').2.2.2.1))
        (X₂ := fun t ω ↦ Z_proc (visitTimeSet Z_proc A t ω) ω)
        (v₀ := Q₀ x u j) (ω := ω)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun m ↦ congrArg ((1 / 2 : ℝ) * ·) (hstep_visit' m)) k
    simpa only [Function.comp_def, hvisit_eq] using hsub

/-- **Corollary 2.1 under Section 2.2 bottleneck reachability (`\label{reach}`,
`\label{sgd_inf}`)**: derives the uniform geometric ergodicity of
`returnKernel (infExploreCoupledKernel mPMF P_w T γ)` from `infExploreCoupledReturnKernel_ergodic`
and concludes full-time convergence of `indLearnThetaIter` and `indLearnQIter` to the global
`L^2(trainedMeasureInf P x)` minimizers. -/
theorem corollary_sgd_inf_of_bottleneck {Ω W X U : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {mPMF : MeasurableSpace (PMF X)}
    [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P_prob : Measure Ω} (P_w : Measure W) [IsProbabilityMeasure P_w]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hP_inv : (commonNoiseMfKernel mPMF T P_w γ).Invariant P)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    {d : ℕ} {x : X} {u : U}
    (hx_pos : 0 < ∫ ν, (ν x).toReal ∂P)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    {μ₀ : Measure (PMF X × X × U × X × PMF X)} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → PMF X × X × U × X × PMF X}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : @HasLaw _ _ _ _ (fun ω t ↦ Z_proc t ω)
      (@markovChainLaw _ _ μ₀ (infExploreCoupledKernel mPMF P_w T γ)
        (isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas)) P_prob)
    (μStar : PMF X) (xStar : X) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hhit : ∀ (μ : PMF X) (x' : X), ENNReal.ofReal ε₀ ≤
      ∫⁻ w in {w | meanFieldStep T μ (γ w) = μStar},
        policyStepKernel T μ (γ w) x' xStar ∂P_w)
    (hto_x : xStar ≠ x → 0 < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      policyStepKernel T μStar (γ w) xStar x ∂P_w)
    (hfrom_x : 0 < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      γ w x u * T x u μStar xStar ∂P_w)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_x := trainedMeasureInf P x
    let kFeat := fun μ : PMF X ↦ WithLp.toLp 2 (Φ x u μ)
    let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
    ∃ (θStar : Fin d → ℝ) (QStar : Fin d → X → ℝ),
      IsL2Minimizer P_x (Φ x u) (c x u) θStar ∧
      (∀ j : X, IsL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) (fun r ↦ QStar r j)) ∧
      (∀ᵐ ω ∂P_prob,
        (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
        ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
        Tendsto (fun t ↦ sgdPopLoss kFeat (c x u) P_x
          (indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω))
          atTop (𝓝 (sgdPopLoss kFeat (c x u) P_x (WithLp.toLp 2 θStar)))) ∧
      (∀ j : X, ∀ᵐ ω ∂P_prob,
        Tendsto (fun t ↦ sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x
          (indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω))
          atTop (𝓝 (sgdPopLoss kFeat (fun μ ↦ (T x u μ j).toReal) P_x
            (WithLp.toLp 2 (fun r ↦ QStar r j))))) := by
  have hexp := pos_expected_gamma_of_lintegral_mul_pos P_w T γ μStar xStar (hγ_meas x u) hfrom_x
  obtain ⟨L, δ_hit, K_erg, ρ, hL, hδ_hit, hρ0, hρ1, hA_lb, _, _, _, _, herg⟩ :=
    infExploreCoupledReturnKernel_ergodic P_w T γ hP_inv hm_eval hF hγ_meas hT_meas
      μStar xStar hε₀ hhit hto_x hfrom_x
  exact corollary_sgd_inf P_w T γ hP_inv hm_eval hF hγ_meas hT_meas hx_pos hexp hΦ_meas
    hΦ_bdd hc_meas hc_bdd hZ_meas hZ_law hL hδ_hit hρ0 hρ1 hA_lb herg hβ_nn hβ_nsum hβ_sq
    hβ_bv θ₀ Q₀

/-- **Corollary 2.1 under bottleneck reachability and positive-definite Gram matrix**: derives
unique global `L^2(trainedMeasureInf P x)` minimizers and a.s. full-time parameter convergence
of `indLearnThetaIter` and `indLearnQIter` directly from Section 2.2 bottleneck reachability and
`0 < minGramEigenvalue`. -/
theorem corollary_sgd_inf_posDef_of_bottleneck {Ω W X U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W] [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {mPMF : MeasurableSpace (PMF X)}
    [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P_prob : Measure Ω} (P_w : Measure W) [IsProbabilityMeasure P_w]
    (T : X → U → PMF X → PMF X) (γ : W → X → PMF U)
    {P : Measure (PMF X)} [IsProbabilityMeasure P]
    (hP_inv : (commonNoiseMfKernel mPMF T P_w γ).Invariant P)
    (hm_eval : ∀ j : X, Measurable (fun μ : PMF X ↦ (μ j).toReal))
    (hF : Measurable (fun p : PMF X × W ↦ meanFieldStep T p.1 (γ p.2)))
    (hγ_meas : ∀ (x' : X) (u' : U), Measurable (fun w : W ↦ (γ w x' u').toReal))
    (hT_meas : ∀ (x' : X) (u' : U) (j : X),
      Measurable (fun μ : PMF X ↦ (T x' u' μ j).toReal))
    {d : ℕ} (hd : 0 < d) {x : X} {u : U}
    (hx_pos : 0 < ∫ ν, (ν x).toReal ∂P)
    {Φ : X → U → PMF X → Fin d → ℝ} (hΦ_meas : Measurable (Φ x u))
    (hΦ_bdd : ∀ μ k, |Φ x u μ k| ≤ 1)
    (hlam : 0 < minGramEigenvalue (trainedMeasureInf P x) hd (Φ x u))
    {c : X → U → PMF X → ℝ} {M_c : ℝ} (hc_meas : Measurable (c x u))
    (hc_bdd : ∀ μ, |c x u μ| ≤ M_c)
    {μ₀ : Measure (PMF X × X × U × X × PMF X)} [IsProbabilityMeasure μ₀]
    {Z_proc : ℕ → Ω → PMF X × X × U × X × PMF X}
    (hZ_meas : ∀ t, Measurable (Z_proc t))
    (hZ_law : @HasLaw _ _ _ _ (fun ω t ↦ Z_proc t ω)
      (@markovChainLaw _ _ μ₀ (infExploreCoupledKernel mPMF P_w T γ)
        (isMarkovKernel_infExploreCoupledKernel P_w T γ hF hγ_meas hT_meas)) P_prob)
    (μStar : PMF X) (xStar : X) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hhit : ∀ (μ : PMF X) (x' : X), ENNReal.ofReal ε₀ ≤
      ∫⁻ w in {w | meanFieldStep T μ (γ w) = μStar},
        policyStepKernel T μ (γ w) x' xStar ∂P_w)
    (hto_x : xStar ≠ x → 0 < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      policyStepKernel T μStar (γ w) xStar x ∂P_w)
    (hfrom_x : 0 < ∫⁻ w in {w | meanFieldStep T μStar (γ w) = μStar},
      γ w x u * T x u μStar xStar ∂P_w)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_nsum : ¬ Summable β)
    (hβ_sq : Summable (fun k ↦ β k ^ 2)) (hβ_bv : Summable (fun k ↦ |β (k + 1) - β k|))
    (θ₀ : X → U → EuclideanSpace ℝ (Fin d))
    (Q₀ : X → U → X → EuclideanSpace ℝ (Fin d)) :
    let P_x := trainedMeasureInf P x
    let A : Set (PMF X × X × U × X × PMF X) := {z | z.2.1 = x ∧ z.2.2.1 = u}
    let α : ℕ → X → U → Ω → ℝ := fun t x' u' ω ↦
      visitStepSize Z_proc {z | z.2.1 = x' ∧ z.2.2.1 = u'} β t ω
    (∃! θStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_x (Φ x u) (c x u) θStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          (∀ t, 0 ≤ α t x u ω) ∧ (∀ t, Z_proc t ω ∉ A → α t x u ω = 0) ∧
          ¬ Summable (fun t ↦ α t x u ω) ∧ Summable (fun t ↦ α t x u ω ^ 2) ∧
          Tendsto (fun t ↦ indLearnThetaIter Φ c α (fun m ω' ↦ (Z_proc m ω').2.1)
            (fun m ω' ↦ (Z_proc m ω').2.2.1) (fun m ω' ↦ (Z_proc m ω').1) θ₀ x u t ω)
            atTop (𝓝 θStar)) ∧
    (∀ j : X, ∃! qStar : EuclideanSpace ℝ (Fin d),
      IsL2Minimizer P_x (Φ x u) (fun μ ↦ (T x u μ j).toReal) qStar.ofLp ∧
        ∀ᵐ ω ∂P_prob,
          Tendsto (fun t ↦ indLearnQIter Φ α (fun m ω' ↦ (Z_proc m ω').2.2.2.1)
            (fun m ω' ↦ (Z_proc m ω').1) Q₀ x u j t ω)
            atTop (𝓝 qStar)) := by
  have hexp := pos_expected_gamma_of_lintegral_mul_pos P_w T γ μStar xStar (hγ_meas x u) hfrom_x
  obtain ⟨L, δ_hit, K_erg, ρ, hL, hδ_hit, hρ0, hρ1, hA_lb, _, _, _, _, herg⟩ :=
    infExploreCoupledReturnKernel_ergodic P_w T γ hP_inv hm_eval hF hγ_meas hT_meas
      μStar xStar hε₀ hhit hto_x hfrom_x
  exact corollary_sgd_inf_posDef P_w T γ hP_inv hm_eval hF hγ_meas hT_meas hd hx_pos hexp
    hΦ_meas hΦ_bdd hlam hc_meas hc_bdd hZ_meas hZ_law hL hδ_hit hρ0 hρ1 hA_lb herg hβ_nn
    hβ_nsum hβ_sq hβ_bv θ₀ Q₀

end CorollarySGDInf

end

end Papers.arxiv_2408_00991

end
