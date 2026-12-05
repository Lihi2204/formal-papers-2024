module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05366.EllipticGeometry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2409_05366.ParabolicCompactness
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Shifted reaction-diffusion cylinder limits (Appendix Lemma 5.3)

This module formalizes the repaired version of Appendix Lemma 5.3 and the `ω`-limit cylinder
extraction theorem of Liu and Yang (`arXiv:2409.05366v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05366.exists_subseq_shifted_reactionDiffusion_limit`: given `t_seq → ∞`
  and standing solution bounds, extracts a strictly increasing subsequence `σ`, a limiting
  solution `u_inf ∈ C^{2,1}(B_1(0) × [1 - ε₁, 1 + ε₁]) ∩ C(\overline{B_1(0)} × [1 - ε₁, 1 + ε₁])`,
  and a limiting nonlinearity `f_inf` such that `u_{σ(j)} → u_inf` uniformly on
  `closedBall 0 1 × [1 - ε₁, 1 + ε₁]` and in `C^{2,1}` on every compact interior cylinder
  `closedBall 0 R × [1 - ε₁, 1 + ε₁]` (`R ∈ (0, 1)`), while `f_{σ(j)} → f_inf` uniformly on
  `(0, 1) × (0, M'] × [1 - ε₁, 1 + ε₁]` for every `M' > 0`.
* `Papers.arxiv_2409_05366.exists_limit_cylinder_of_mem_omegaLimitSet`: packages the limiting
  parabolic cylinder `(u_inf, f_inf)` passing through `φ ∈ omegaLimitSet u` at `t = 1` with all
  regularity, sign, Lipschitz, continuity, and `(F3)` monotonicity properties required for the
  moving-plane method.

## Source correspondence

* `exists_subseq_shifted_reactionDiffusion_limit`: Lemma 5.3
  (`\label{Convergence_of_sequences}`, `main.tex` lines 763–849) in `arXiv:2409.05366v1`.
* `exists_limit_cylinder_of_mem_omegaLimitSet`: cylinder construction along `φ ∈ ω(u)`
  (`main.tex` lines 467–562) in `arXiv:2409.05366v1`.

## Formalization Notes

* Lemma 5.3 (`\label{Convergence_of_sequences}`, `arXiv:2409.05366v1`): Arzelà–Ascoli yields
  convergence along a subsequence `σ(j)` (refuted for the full sequence by
  `counterexample_no_full_seq_convergence`); uniform convergence of `f_{σ(j)}` holds on positive
  states `(0, M']` (`(F2)` constrains `u > 0`, refuted on `[-M, M]` by
  `counterexample_no_subseq_convergence_on_neg_u`), extended Lipschitz-continuously to `[-M, 0]`
  and matched at `r = 0` via `f_inf 0 s t = ∂_t u_inf(0, t) - Δ u_inf(0, t)`; and `C^{2,1}`
  convergence of `u_{σ(j)}` holds on compact interior cylinders `closedBall 0 R × [1 - ε₁, 1 + ε₁]`
  (`R ∈ (0, 1)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private lemma dist_fst_le' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.1 q.1 ≤ dist p q :=
  (le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans_eq (Prod.dist_eq (x := p) (y := q)).symm

private lemma dist_snd_le' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.2 q.2 ≤ dist p q :=
  (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_eq (Prod.dist_eq (x := p) (y := q)).symm

/-! ### Section 1: Normed-Target Arzelà–Ascoli and Cantor Diagonal Subsequences -/

private lemma continuousOn_of_modulus {α β : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup β] {K : Set α} {F : α → β} {ρ : ℝ → ℝ}
    (hρ : Tendsto ρ (𝓝 0) (𝓝 0))
    (hmod : ∀ p ∈ K, ∀ q ∈ K, ‖F p - F q‖ ≤ ρ (dist p q)) :
    ContinuousOn F K := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := (Metric.tendsto_nhds_nhds.1 hρ) ε hε
  refine ⟨δ, hδ, fun q hq hqp ↦ ?_⟩
  rw [dist_eq_norm]
  have hρ_lt : |ρ (dist q p)| < ε := by
    have h0 : dist (dist q p) 0 < δ := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hqp
    simpa [Real.dist_eq] using hδ_lt h0
  calc ‖F q - F p‖ = ‖F p - F q‖ := norm_sub_rev _ _
    _ ≤ ρ (dist p q) := hmod p hp q hq
    _ = ρ (dist q p) := by rw [dist_comm]
    _ ≤ |ρ (dist q p)| := le_abs_self _
    _ < ε := hρ_lt

private lemma exists_subseq_tendstoUniformlyOn_proper {α β : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup β] [ProperSpace β] {K : Set α} (hK : IsCompact K)
    {F : ℕ → α → β} {B : ℝ} (hF_bdd : ∀ k, ∀ p ∈ K, ‖F k p‖ ≤ B)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (𝓝 0) (𝓝 0))
    (hmod : ∀ k, ∀ p ∈ K, ∀ q ∈ K, ‖F k p - F k q‖ ≤ ρ (dist p q)) :
    ∃ g : α → β, ContinuousOn g K ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (fun j ↦ F (σ j)) g atTop K := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hF_cont (k : ℕ) : ContinuousOn (F k) K := continuousOn_of_modulus hρ (hmod k)
  let G : ℕ → C(K, β) := fun k ↦ ⟨K.domRestrict (F k), (hF_cont k).domRestrict⟩
  have hGeq : Equicontinuous fun k ↦ ⇑(G k) :=
    Metric.equicontinuous_of_continuity_modulus ρ hρ _ fun p q k ↦ by
      simpa [G, dist_eq_norm, Subtype.dist_eq, norm_sub_rev] using hmod k p p.2 q q.2
  obtain ⟨g₀, -, σ, hσ, hlim⟩ := (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hGeq
    fun p ↦ ⟨closedBall (0 : β) B, isCompact_closedBall 0 B,
      fun k ↦ by simpa [G, dist_zero_right] using hF_bdd k p p.2⟩).tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  classical
  let g : α → β := fun p ↦ if hp : p ∈ K then g₀ ⟨p, hp⟩ else 0
  have hg_eq (p : K) : g p.1 = g₀ p := by simp [g, p.2]
  refine ⟨g, continuousOn_iff_continuous_domRestrict.2
    (g₀.continuous.congr fun p ↦ (hg_eq p).symm), σ, hσ,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformly_iff.1 hunif) ε hε] with j hj p hp
  simpa [G, hg_eq ⟨p, hp⟩] using hj ⟨p, hp⟩

private lemma tendstoUniformlyOn_comp_strictMono {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {g : α → β} {S : Set α} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h : TendstoUniformlyOn F g atTop S) :
    TendstoUniformlyOn (fun j ↦ F (ψ j)) g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  exact hψ.tendsto_atTop.eventually (h ε hε)

private lemma tendstoUniformlyOn_shift_nat {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {g : α → β} {S : Set α} (n₀ : ℕ)
    (h : TendstoUniformlyOn (fun j ↦ F (n₀ + j)) g atTop S) :
    TendstoUniformlyOn F g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h ε hε)
  refine eventually_atTop.2 ⟨n₀ + N₀, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right n₀ N₀) hk)
  have hd : N₀ ≤ d := by omega
  simpa [Nat.add_assoc] using hN₀ d hd

private lemma tendsto_at_pair {α β γ : Type*} [UniformSpace γ]
    {F : ℕ → α × β → γ} {g : α × β → γ} {s : Set (α × β)}
    (h : TendstoUniformlyOn F g atTop s) (a : α) (b : β) (hab : (a, b) ∈ s) :
    Tendsto (fun j ↦ F j (a, b)) atTop (𝓝 (g (a, b))) :=
  h.tendsto_at hab

private def cantorChain {P : ℕ → (ℕ → ℕ) → Prop} {k₀ : ℕ} (τ₀ : ℕ → ℕ)
    (hτ₀ : StrictMono τ₀) (hτ₀_ge : ∀ j, k₀ ≤ τ₀ j)
    (hrefine : ∀ n (τ : ℕ → ℕ), StrictMono τ → (∀ j, k₀ ≤ τ j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P n (τ ∘ ρ)) :
    ℕ → { τ : ℕ → ℕ // StrictMono τ ∧ ∀ j, k₀ ≤ τ j }
  | 0 => ⟨τ₀, hτ₀, hτ₀_ge⟩
  | n + 1 =>
    let prev := cantorChain τ₀ hτ₀ hτ₀_ge hrefine n
    let ρ := Classical.choose (hrefine n prev.1 prev.2.1 prev.2.2)
    let hρ := Classical.choose_spec (hrefine n prev.1 prev.2.1 prev.2.2)
    ⟨prev.1 ∘ ρ, prev.2.1.comp hρ.1, fun j ↦ prev.2.2 (ρ j)⟩

private def cantorStep {P : ℕ → (ℕ → ℕ) → Prop} {k₀ : ℕ} (τ₀ : ℕ → ℕ)
    (hτ₀ : StrictMono τ₀) (hτ₀_ge : ∀ j, k₀ ≤ τ₀ j)
    (hrefine : ∀ n (τ : ℕ → ℕ), StrictMono τ → (∀ j, k₀ ≤ τ j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P n (τ ∘ ρ)) (n : ℕ) : ℕ → ℕ :=
  let prev := cantorChain τ₀ hτ₀ hτ₀_ge hrefine n
  Classical.choose (hrefine n prev.1 prev.2.1 prev.2.2)

private lemma cantorStep_strictMono {P : ℕ → (ℕ → ℕ) → Prop} {k₀ : ℕ} (τ₀ : ℕ → ℕ)
    (hτ₀ : StrictMono τ₀) (hτ₀_ge : ∀ j, k₀ ≤ τ₀ j)
    (hrefine : ∀ n (τ : ℕ → ℕ), StrictMono τ → (∀ j, k₀ ≤ τ j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P n (τ ∘ ρ)) (n : ℕ) :
    StrictMono (cantorStep τ₀ hτ₀ hτ₀_ge hrefine n) :=
  let prev := cantorChain τ₀ hτ₀ hτ₀_ge hrefine n
  (Classical.choose_spec (hrefine n prev.1 prev.2.1 prev.2.2)).1

private lemma cantorChain_spec {P : ℕ → (ℕ → ℕ) → Prop} {k₀ : ℕ} (τ₀ : ℕ → ℕ)
    (hτ₀ : StrictMono τ₀) (hτ₀_ge : ∀ j, k₀ ≤ τ₀ j)
    (hrefine : ∀ n (τ : ℕ → ℕ), StrictMono τ → (∀ j, k₀ ≤ τ j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P n (τ ∘ ρ)) (n : ℕ) :
    P n (cantorChain τ₀ hτ₀ hτ₀_ge hrefine (n + 1)).1 :=
  let prev := cantorChain τ₀ hτ₀ hτ₀_ge hrefine n
  (Classical.choose_spec (hrefine n prev.1 prev.2.1 prev.2.2)).2

private def cantorLift (step : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | d + 1 => cantorLift step n d ∘ step (n + d)

private lemma cantorLift_strictMono {step : ℕ → ℕ → ℕ}
    (hstep : ∀ n, StrictMono (step n)) (n d : ℕ) :
    StrictMono (cantorLift step n d) := by
  induction d with
  | zero => exact strictMono_id
  | succ d ih => exact ih.comp (hstep (n + d))

private lemma exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop} {k₀ : ℕ} (τ₀ : ℕ → ℕ)
    (hτ₀ : StrictMono τ₀) (hτ₀_ge : ∀ j, k₀ ≤ τ₀ j)
    (hrefine : ∀ n (τ : ℕ → ℕ), StrictMono τ → (∀ j, k₀ ≤ τ j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P n (τ ∘ ρ))
    (hsub : ∀ n (τ ψ : ℕ → ℕ), StrictMono τ → StrictMono ψ → P n τ → P n (τ ∘ ψ))
    (hshift : ∀ n (τ : ℕ → ℕ) (n₀ : ℕ), StrictMono τ →
      P n (fun d ↦ τ (n₀ + d)) → P n τ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, P n (τ₀ ∘ ψ) := by
  let ch := cantorChain τ₀ hτ₀ hτ₀_ge hrefine
  let st := cantorStep τ₀ hτ₀ hτ₀_ge hrefine
  have hst_sm : ∀ n, StrictMono (st n) := cantorStep_strictMono τ₀ hτ₀ hτ₀_ge hrefine
  have hch_step (n : ℕ) : (ch (n + 1)).1 = (ch n).1 ∘ st n := rfl
  have hch_add (n d : ℕ) : (ch (n + d)).1 = (ch n).1 ∘ cantorLift st n d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      calc (ch (n + (d + 1))).1 = (ch (n + d + 1)).1 := rfl
        _ = (ch (n + d)).1 ∘ st (n + d) := hch_step (n + d)
        _ = ((ch n).1 ∘ cantorLift st n d) ∘ st (n + d) := by rw [ih]
        _ = (ch n).1 ∘ cantorLift st n (d + 1) := rfl
  let φ₀ (n : ℕ) : ℕ → ℕ := cantorLift st 0 n
  have hφ₀_eq (n : ℕ) : (ch n).1 = τ₀ ∘ φ₀ n := by
    have h := hch_add 0 n
    rw [Nat.zero_add] at h
    exact h
  let ψ (k : ℕ) : ℕ := φ₀ (k + 1) k
  have hψ_sm : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    have hlt_tau : (ch (k + 1)).1 k < (ch (k + 1)).1 (k + 1) :=
      (ch (k + 1)).2.1 (Nat.lt_succ_self k)
    have hle_step : (ch (k + 1)).1 (k + 1) ≤ (ch (k + 2)).1 (k + 1) := by
      rw [hch_step (k + 1)]
      exact (ch (k + 1)).2.1.monotone ((hst_sm (k + 1)).id_le (k + 1))
    have h1 : τ₀ (ψ k) = (ch (k + 1)).1 k := by
      change (τ₀ ∘ φ₀ (k + 1)) k = _; rw [← hφ₀_eq (k + 1)]
    have h2 : τ₀ (ψ (k + 1)) = (ch (k + 2)).1 (k + 1) := by
      change (τ₀ ∘ φ₀ (k + 2)) (k + 1) = _; rw [← hφ₀_eq (k + 2)]
    exact hτ₀.lt_iff_lt.1 (by rw [h1, h2]; exact lt_of_lt_of_le hlt_tau hle_step)
  refine ⟨ψ, hψ_sm, fun n ↦ hshift n (τ₀ ∘ ψ) n (hτ₀.comp hψ_sm) ?_⟩
  let tail (d : ℕ) : ℕ := cantorLift st (n + 1) d (n + d)
  have htail_sm : StrictMono tail := strictMono_nat_of_lt_succ fun d ↦ by
    have hle : n + d + 1 ≤ st (n + 1 + d) (n + d + 1) :=
      (hst_sm (n + 1 + d)).id_le (n + d + 1)
    have hlt : n + d < st (n + 1 + d) (n + d + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
    exact (cantorLift_strictMono hst_sm (n + 1) d) hlt
  have hseq_eq : (fun d ↦ (τ₀ ∘ ψ) (n + d)) = (ch (n + 1)).1 ∘ tail := funext fun d ↦ by
    have heq1 : (τ₀ ∘ ψ) (n + d) = (ch (n + d + 1)).1 (n + d) := by
      change (τ₀ ∘ φ₀ (n + d + 1)) (n + d) = _
      rw [← hφ₀_eq (n + d + 1)]
    have heq2 : (ch (n + d + 1)).1 (n + d) =
        (ch (n + 1)).1 (cantorLift st (n + 1) d (n + d)) := by
      rw [show n + d + 1 = (n + 1) + d by omega, hch_add (n + 1) d]; rfl
    exact heq1.trans heq2
  rw [hseq_eq]
  exact hsub n (ch (n + 1)).1 tail (ch (n + 1)).2.1 htail_sm
    (cantorChain_spec τ₀ hτ₀ hτ₀_ge hrefine n)

/-! ### Section 2: `(F2)` Zero-State Extension, Radial Clamping, and RHS Hölder Bounds -/

private lemma satisfiesF2With_at_zero {α ε₀ H : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2With α ε₀ H f) {τ : ℝ} (hτ : 0 < τ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (max 0 (τ - ε₀)) (τ + ε₀))
    (ht₂ : t₂ ∈ Icc (max 0 (τ - ε₀)) (τ + ε₀)) :
    |f r₁ 0 t₁ - f r₂ 0 t₂| ≤ H * (|r₁ - r₂| ^ α + |t₁ - t₂| ^ (α / 2)) := by
  obtain ⟨L₁, _hL₁, hLip₁⟩ := hf1 1 zero_lt_one
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ : ℝ := min 1 (ε / (2 * L₁ + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ_Icc : δ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, min_le_left _ _⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht₁_nn : 0 ≤ t₁ := (le_max_left 0 (τ - ε₀)).trans ht₁.1
  have ht₂_nn : 0 ≤ t₂ := (le_max_left 0 (τ - ε₀)).trans ht₂.1
  have h1 := hLip₁ r₁ hr₁ 0 h0_Icc δ hδ_Icc t₁ ht₁_nn
  have h2 := hLip₁ r₂ hr₂ δ hδ_Icc 0 h0_Icc t₂ ht₂_nn
  have h3 := hf2.2.2.2.2 τ hτ δ hδ_pos r₁ hr₁ r₂ hr₂ t₁ ht₁ t₂ ht₂
  rw [zero_sub, abs_neg, abs_of_pos hδ_pos] at h1
  rw [sub_zero, abs_of_pos hδ_pos] at h2
  have hLδ : 2 * L₁ * δ < ε := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (2 * L₁ + 1)))
      (by linarith : 0 ≤ 2 * L₁)
    have hlt : 2 * L₁ * (ε / (2 * L₁ + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact hle.trans_lt hlt
  have htri : |f r₁ 0 t₁ - f r₂ 0 t₂| ≤ |f r₁ 0 t₁ - f r₁ δ t₁| +
      |f r₁ δ t₁ - f r₂ δ t₂| + |f r₂ δ t₂ - f r₂ 0 t₂| := by
    linarith [abs_sub_le (f r₁ 0 t₁) (f r₁ δ t₁) (f r₂ 0 t₂),
      abs_sub_le (f r₁ δ t₁) (f r₂ δ t₂) (f r₂ 0 t₂)]
  linarith

private def clampUnit (k : ℕ) (r : ℝ) : ℝ :=
  max (1 / ((k : ℝ) + 3)) (min (1 - 1 / ((k : ℝ) + 3)) r)

private lemma clampUnit_mem_Ioo (k : ℕ) (r : ℝ) : clampUnit k r ∈ Ioo (0 : ℝ) 1 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ_pos : 0 < 1 / ((k : ℝ) + 3) := by positivity
  have hδ_le : 1 / ((k : ℝ) + 3) ≤ 1 / 3 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hk3
  refine ⟨lt_of_lt_of_le hδ_pos (le_max_left _ _), max_lt (by linarith) ?_⟩
  exact (min_le_left _ _).trans_lt (by linarith)

private lemma abs_clampUnit_sub_le (k : ℕ) (r₁ r₂ : ℝ) :
    |clampUnit k r₁ - clampUnit k r₂| ≤ |r₁ - r₂| := by
  have hmin : |min (1 - 1 / ((k : ℝ) + 3)) r₁ - min (1 - 1 / ((k : ℝ) + 3)) r₂| ≤
      |r₁ - r₂| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (r₁ - r₂))] using
      abs_min_sub_min_le_max (1 - 1 / ((k : ℝ) + 3)) r₁ (1 - 1 / ((k : ℝ) + 3)) r₂
  rw [clampUnit, clampUnit, max_comm (1 / ((k : ℝ) + 3)), max_comm (1 / ((k : ℝ) + 3))]
  exact (abs_max_sub_max_le_abs _ _ _).trans hmin

private lemma abs_sub_clampUnit_le (k : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |r - clampUnit k r| ≤ 1 / ((k : ℝ) + 3) := by
  set δ : ℝ := 1 / ((k : ℝ) + 3)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  change |r - max δ (min (1 - δ) r)| ≤ δ
  rcases le_total r δ with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith [hr.1]
  · rcases le_total r (1 - δ) with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
      exact hδ_pos.le
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith [hr.2]

private lemma nonzero_approx_in_ball' {N : ℕ} (hN : 1 ≤ N) {x : Euc N} (hx : x ∈ ball 0 1) :
    ∃ z : ℕ → Euc N, (∀ m, z m ∈ ball (0 : Euc N) 1 ∧ z m ≠ 0) ∧
      Tendsto z atTop (𝓝[ball 0 1] x) := by
  have hpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  by_cases hx0 : x = 0
  · subst hx0
    let z (m : ℕ) : Euc N := (1 / ((m : ℝ) + 2)) • firstBasis N
    have hz (m : ℕ) : z m ∈ ball (0 : Euc N) 1 ∧ z m ≠ 0 := by
      have hc_pos : 0 < 1 / ((m : ℝ) + 2) := by positivity
      refine ⟨?_, smul_ne_zero hc_pos.ne' (firstBasis_ne_zero hpos)⟩
      rw [mem_ball_zero_iff, norm_smul, norm_firstBasis hpos, mul_one,
        Real.norm_of_nonneg hc_pos.le]
      exact (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have htend : Tendsto z atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun m ↦ by dsimp; push_cast; ring
      simpa [z] using h0.smul_const (firstBasis N)
    exact ⟨z, hz, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall fun m ↦ (hz m).1)⟩
  · exact ⟨fun _ ↦ x, fun _ ↦ ⟨hx, hx0⟩, tendsto_const_nhdsWithin hx⟩

private lemma parabolic_rhs_holder_shifted {N : ℕ} (hN : 1 ≤ N) {α ε₀ H M B_x B_t ε₂ : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2With α ε₀ H f)
    {u : Euc N → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ ball (0 : Euc N) 1, ∀ t > 0, 0 < u x t)
    (hM : 0 < M) (hBx : 0 ≤ B_x) (hBt : 0 ≤ B_t)
    (hu_bdd : ∀ x ∈ closedBall (0 : Euc N) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ ball (0 : Euc N) 1, ∀ t > 0, ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (hut : ∀ x ∈ ball (0 : Euc N) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t)
    (_hε₂_pos : 0 < ε₂) (hε₂_le : ε₂ ≤ ε₀ / 2) (hε₂_half : ε₂ ≤ 1 / 2) :
    ∃ C_H ≥ 0, ∀ τ ≥ (1 : ℝ),
      let u_τ := fun (x : Euc N) (t : ℝ) ↦ u x (t + τ - 1)
      let g_τ := fun (x : Euc N) (t : ℝ) ↦ deriv (u_τ x) t - Δ (fun y ↦ u_τ y t) x
      IsParabolicC21On (ball 0 1) (Icc (1 - ε₂) (1 + ε₂)) u_τ ∧
      (∀ x ∈ ball (0 : Euc N) 1, ∀ t ∈ Icc (1 - ε₂) (1 + ε₂),
        g_τ x t = f ‖x‖ (u_τ x t) (t + τ - 1)) ∧
      (∀ x₁ ∈ ball (0 : Euc N) 1, ∀ x₂ ∈ ball (0 : Euc N) 1,
        ∀ t₁ ∈ Icc (1 - ε₂) (1 + ε₂), ∀ t₂ ∈ Icc (1 - ε₂) (1 + ε₂),
          |g_τ x₁ t₁ - g_τ x₂ t₂| ≤ C_H * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2))) := by
  obtain ⟨hα0, hα1, hε₀, hH, hf2_ineq⟩ := hf2
  obtain ⟨L_M, hLM, hLip⟩ := hf1 M hM
  let C_u : ℝ := B_x * 2 ^ (1 - α) + B_t * (max 1 (1 + ε₂ - (1 - ε₂))) ^ (1 - α / 2)
  let C_H : ℝ := H + L_M * C_u
  have hCu_nn : 0 ≤ C_u := by dsimp [C_u]; positivity
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  refine ⟨C_H, hCH_nn, fun τ hτ ↦ ?_⟩
  let I₂ : Set ℝ := Icc (1 - ε₂) (1 + ε₂)
  let u_τ (x : Euc N) (t : ℝ) : ℝ := u x (t + τ - 1)
  let g_τ (x : Euc N) (t : ℝ) : ℝ := deriv (u_τ x) t - Δ (fun y ↦ u_τ y t) x
  have ht_pos (t : ℝ) (ht : t ∈ Icc (1 - ε₂) (1 + ε₂)) : 0 < t + τ - 1 := by
    linarith [ht.1, hε₂_half]
  have hu_reg : IsParabolicC21On (ball 0 1) I₂ u_τ := by
    have hshift : IsParabolicC21On (ball 0 1) I₂ (fun x t ↦ u x (t + (τ - 1))) :=
      hu_sol.parabolicC21On.timeShift fun t ht ↦ by change 0 < t + (τ - 1); linarith [ht.1]
    simpa only [u_τ, add_sub_assoc] using hshift
  have hdt_eq (x : Euc N) (t : ℝ) : deriv (u_τ x) t = deriv (u x) (t + τ - 1) := by
    have heq : u_τ x = fun s ↦ u x (s + (τ - 1)) := funext fun s ↦ by dsimp [u_τ]; ring_nf
    rw [heq, deriv_comp_add_const, add_sub_assoc]
  have hpde (x : Euc N) (hx : x ∈ ball 0 1) (t : ℝ) (ht : t ∈ Icc (1 - ε₂) (1 + ε₂)) :
      g_τ x t = f ‖x‖ (u_τ x t) (t + τ - 1) := by
    dsimp only [g_τ]; rw [hdt_eq x t]
    exact hu_sol.pde_eq hx (ht_pos t ht)
  have hu_cont : ContinuousOn (Function.uncurry u_τ) (closedBall 0 1 ×ˢ I₂) := by
    refine hu_sol.continuousOn_closedBall.comp
      (continuous_fst.prodMk
        ((continuous_snd.add continuous_const).sub continuous_const)).continuousOn
      fun p hp ↦ ⟨hp.1, (ht_pos p.2 hp.2).le⟩
  have hu_grad : ∀ x ∈ ball (0 : Euc N) 1, ∀ t ∈ I₂, ‖∇ (fun y ↦ u_τ y t) x‖ ≤ B_x :=
    fun x hx t ht ↦ hgrad x hx _ (ht_pos t ht)
  have hu_dt : ∀ x ∈ ball (0 : Euc N) 1, ∀ t ∈ I₂, |deriv (u_τ x) t| ≤ B_t := fun x hx t ht ↦ by
    rw [hdt_eq x t]; exact hut x hx _ (ht_pos t ht)
  have hu_hol {x₁ x₂ : Euc N} (hx₁ : x₁ ∈ ball 0 1) (hx₂ : x₂ ∈ ball 0 1)
      {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I₂) (ht₂ : t₂ ∈ I₂) :
      |u_τ x₁ t₁ - u_τ x₂ t₂| ≤ C_u * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) := by
    have h1 := parabolic_holder_of_bounded_derivs ⟨hα0, hα1⟩ (by linarith : 1 - ε₂ ≤ 1 + ε₂)
      hBx hBt hu_cont hu_reg hu_grad hu_dt
      (ball_subset_closedBall hx₁) (ball_subset_closedBall hx₂) ht₁ ht₂
    set a₁ : ℝ := B_x * 2 ^ (1 - α)
    set a₂ : ℝ := B_t * (max 1 (1 + ε₂ - (1 - ε₂))) ^ (1 - α / 2)
    have ha₁ : 0 ≤ a₁ := by dsimp [a₁]; positivity
    have ha₂ : 0 ≤ a₂ := by dsimp [a₂]; positivity
    have hle : a₁ * ‖x₁ - x₂‖ ^ α + a₂ * |t₁ - t₂| ^ (α / 2) ≤
        (a₁ + a₂) * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) := by
      have hx_nn : 0 ≤ ‖x₁ - x₂‖ ^ α := by positivity
      have ht_nn : 0 ≤ |t₁ - t₂| ^ (α / 2) := by positivity
      nlinarith
    exact h1.trans hle
  refine ⟨hu_reg, hpde, fun x₁ hx₁ x₂ hx₂ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have h_nz (y₁ : Euc N) (hy₁ : y₁ ∈ ball 0 1) (hy₁0 : y₁ ≠ 0)
      (y₂ : Euc N) (hy₂ : y₂ ∈ ball 0 1) (hy₂0 : y₂ ≠ 0) :
      |g_τ y₁ t₁ - g_τ y₂ t₂| ≤ C_H * (‖y₁ - y₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) := by
    have hr₁ : ‖y₁‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hy₁0, mem_ball_zero_iff.1 hy₁⟩
    have hr₂ : ‖y₂‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hy₂0, mem_ball_zero_iff.1 hy₂⟩
    have ⟨ht₁_lo, ht₁_hi⟩ := ht₁
    have ⟨ht₂_lo, ht₂_hi⟩ := ht₂
    have hs₁_Icc : t₁ + τ - 1 ∈ Icc (max 0 (τ - ε₀)) (τ + ε₀) :=
      ⟨max_le (by linarith [ht_pos t₁ ht₁]) (by linarith), by linarith⟩
    have hs₂_Icc : t₂ + τ - 1 ∈ Icc (max 0 (τ - ε₀)) (τ + ε₀) :=
      ⟨max_le (by linarith [ht_pos t₂ ht₂]) (by linarith), by linarith⟩
    have hu₁_pos : 0 < u_τ y₁ t₁ := hu_pos y₁ hy₁ _ (ht_pos t₁ ht₁)
    have hu₁_mem : u_τ y₁ t₁ ∈ Icc (-M) M :=
      abs_le.1 (hu_bdd y₁ (ball_subset_closedBall hy₁) _ (ht_pos t₁ ht₁).le)
    have hu₂_mem : u_τ y₂ t₂ ∈ Icc (-M) M :=
      abs_le.1 (hu_bdd y₂ (ball_subset_closedBall hy₂) _ (ht_pos t₂ ht₂).le)
    have hf2_b := hf2_ineq τ (by linarith) (u_τ y₁ t₁) hu₁_pos ‖y₁‖ hr₁ ‖y₂‖ hr₂
      (t₁ + τ - 1) hs₁_Icc (t₂ + τ - 1) hs₂_Icc
    have hf1_b := hLip ‖y₂‖ hr₂ (u_τ y₁ t₁) hu₁_mem (u_τ y₂ t₂) hu₂_mem
      (t₂ + τ - 1) (ht_pos t₂ ht₂).le
    have hts : |(t₁ + τ - 1) - (t₂ + τ - 1)| = |t₁ - t₂| := by ring_nf
    have hnr : |‖y₁‖ - ‖y₂‖| ^ α ≤ ‖y₁ - y₂‖ ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_norm_sub_norm_le y₁ y₂) hα0.le
    have hf2_c : |f ‖y₁‖ (u_τ y₁ t₁) (t₁ + τ - 1) - f ‖y₂‖ (u_τ y₁ t₁) (t₂ + τ - 1)| ≤
        H * (‖y₁ - y₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) := by
      rw [hts] at hf2_b
      exact hf2_b.trans (mul_le_mul_of_nonneg_left (add_le_add hnr le_rfl) hH)
    have hhol_u := mul_le_mul_of_nonneg_left (hu_hol hy₁ hy₂ ht₁ ht₂) hLM
    rw [hpde y₁ hy₁ t₁ ht₁, hpde y₂ hy₂ t₂ ht₂]
    have htri := abs_sub_le (f ‖y₁‖ (u_τ y₁ t₁) (t₁ + τ - 1))
      (f ‖y₂‖ (u_τ y₁ t₁) (t₂ + τ - 1)) (f ‖y₂‖ (u_τ y₂ t₂) (t₂ + τ - 1))
    dsimp only [C_H]; linarith
  have hg_cont (t : ℝ) (ht : t ∈ I₂) : ContinuousOn (fun y ↦ g_τ y t) (ball 0 1) :=
    (hu_reg.continuousOn_deriv_time.sub hu_reg.continuousOn_laplacian).comp
      (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩
  obtain ⟨z₁, hz₁, hz₁_t⟩ := nonzero_approx_in_ball' hN hx₁
  obtain ⟨z₂, hz₂, hz₂_t⟩ := nonzero_approx_in_ball' hN hx₂
  have hL_tend : Tendsto (fun m : ℕ ↦ |g_τ (z₁ m) t₁ - g_τ (z₂ m) t₂|) atTop
      (𝓝 |g_τ x₁ t₁ - g_τ x₂ t₂|) :=
    (((hg_cont t₁ ht₁ x₁ hx₁).tendsto.comp hz₁_t).sub
      ((hg_cont t₂ ht₂ x₂ hx₂).tendsto.comp hz₂_t)).abs
  have hR_tend : Tendsto (fun m : ℕ ↦ C_H * (‖z₁ m - z₂ m‖ ^ α + |t₁ - t₂| ^ (α / 2))) atTop
      (𝓝 (C_H * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)))) := by
    have hdiff := (hz₁_t.mono_right nhdsWithin_le_nhds).sub (hz₂_t.mono_right nhdsWithin_le_nhds)
    have hrpow : Tendsto (fun m : ℕ ↦ ‖z₁ m - z₂ m‖ ^ α) atTop (𝓝 (‖x₁ - x₂‖ ^ α)) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).tendsto _).comp hdiff.norm
    exact (hrpow.add tendsto_const_nhds).const_mul C_H
  exact le_of_tendsto_of_tendsto hL_tend hR_tend
    (Eventually.of_forall fun m ↦ h_nz _ (hz₁ m).1 (hz₁ m).2 _ (hz₂ m).1 (hz₂ m).2)

/-! ### Section 3: Rebuilding `C^{2,1}` Regularity on Open Interior Balls -/

private lemma uniform_c21_limit_on_ball {N : ℕ} {R ε₁ ε₃ : ℝ} (_hR : 0 < R)
    (_hε₁ : 0 < ε₁) (hε₁₃ : ε₁ < ε₃)
    {u_seq : ℕ → Euc N → ℝ → ℝ} {u_inf : Euc N → ℝ → ℝ}
    {v₁ : Euc N × ℝ → (Euc N →L[ℝ] ℝ)}
    {v₂ : Euc N × ℝ → (Euc N →L[ℝ] Euc N →L[ℝ] ℝ)}
    {v_t : Euc N × ℝ → ℝ}
    (hu_reg : ∀ j, IsParabolicC21On (ball 0 1) (Icc (1 - ε₃) (1 + ε₃)) (u_seq j))
    (hR1 : R < 1)
    (hu_lim : TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ u_seq j p.1 p.2)
      (Function.uncurry u_inf) atTop (closedBall 0 R ×ˢ Icc (1 - ε₃) (1 + ε₃)))
    (hv₁_lim : TendstoUniformlyOn
      (fun j (p : Euc N × ℝ) ↦ fderiv ℝ (fun y ↦ u_seq j y p.2) p.1)
      v₁ atTop (closedBall 0 R ×ˢ Icc (1 - ε₃) (1 + ε₃)))
    (hv₂_lim : TendstoUniformlyOn
      (fun j (p : Euc N × ℝ) ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u_seq j y p.2)) p.1)
      v₂ atTop (closedBall 0 R ×ˢ Icc (1 - ε₃) (1 + ε₃)))
    (hvt_lim : TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ deriv (u_seq j p.1) p.2)
      v_t atTop (closedBall 0 R ×ˢ Icc (1 - ε₃) (1 + ε₃)))
    (hv₂_cont : ContinuousOn v₂ (closedBall 0 R ×ˢ Icc (1 - ε₃) (1 + ε₃))) :
    (∀ x ∈ ball (0 : Euc N) R, ∀ t ∈ Icc (1 - ε₁) (1 + ε₁),
      fderiv ℝ (fun y ↦ u_inf y t) x = v₁ (x, t) ∧
      fderiv ℝ (fderiv ℝ (fun y ↦ u_inf y t)) x = v₂ (x, t) ∧
      DifferentiableAt ℝ (u_inf x) t ∧ deriv (u_inf x) t = v_t (x, t) ∧
      ContDiffAt ℝ 2 (fun y ↦ u_inf y t) x) := by
  set I₃ : Set ℝ := Icc (1 - ε₃) (1 + ε₃)
  set I₁ : Set ℝ := Icc (1 - ε₁) (1 + ε₁)
  have hI₁₃ : I₁ ⊆ I₃ := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsp_eq : ∀ t ∈ I₁, ∀ y ∈ ball (0 : Euc N) R,
      HasFDerivAt (fun z ↦ u_inf z t) (v₁ (y, t)) y ∧
      HasFDerivAt (fun z ↦ v₁ (z, t)) (v₂ (y, t)) y := by
    intro t ht y hy
    have ht₃ : t ∈ I₃ := hI₁₃ ht
    have hslice_u : TendstoUniformlyOn (fun j z ↦ u_seq j z t) (fun z ↦ u_inf z t) atTop
        (ball 0 R) := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      ((Metric.tendstoUniformlyOn_iff.1 hu_lim) ε hε).mono fun _ hj z hz ↦
        hj (z, t) ⟨ball_subset_closedBall hz, ht₃⟩
    have hslice_v₁ : TendstoUniformlyOn (fun j z ↦ fderiv ℝ (fun w ↦ u_seq j w t) z)
        (fun z ↦ v₁ (z, t)) atTop (ball 0 R) := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      ((Metric.tendstoUniformlyOn_iff.1 hv₁_lim) ε hε).mono fun _ hj z hz ↦
        hj (z, t) ⟨ball_subset_closedBall hz, ht₃⟩
    have hslice_v₂ :
        TendstoUniformlyOn (fun j z ↦ fderiv ℝ (fderiv ℝ (fun w ↦ u_seq j w t)) z)
          (fun z ↦ v₂ (z, t)) atTop (ball 0 R) := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      ((Metric.tendstoUniformlyOn_iff.1 hv₂_lim) ε hε).mono fun _ hj z hz ↦
        hj (z, t) ⟨ball_subset_closedBall hz, ht₃⟩
    have hfd1 := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hslice_v₁
      (fun j z hz ↦ ((hu_reg j).contDiffAt (ball_subset_ball hR1.le hz) ht₃).differentiableAt
        (by norm_num) |>.hasFDerivAt)
      (fun z hz ↦ hslice_u.tendsto_at hz) hy
    have hfd2 := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hslice_v₂
      (fun j z hz ↦ (((hu_reg j).contDiffAt (ball_subset_ball hR1.le hz) ht₃).fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt)
      (fun z hz ↦ hslice_v₁.tendsto_at hz) hy
    exact ⟨hfd1, hfd2⟩
  intro x hx t ht
  have hf1 (y : Euc N) (hy : y ∈ ball 0 R) : fderiv ℝ (fun z ↦ u_inf z t) y = v₁ (y, t) :=
    (hsp_eq t ht y hy).1.fderiv
  have hfev : fderiv ℝ (fun z ↦ u_inf z t) =ᶠ[𝓝 x] fun z ↦ v₁ (z, t) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hf1
  have hfd2_u : HasFDerivAt (fderiv ℝ (fun z ↦ u_inf z t)) (v₂ (x, t)) x :=
    (hsp_eq t ht x hx).2.congr_of_eventuallyEq hfev
  have ht₃ : t ∈ I₃ := hI₁₃ ht
  have ht_oo : t ∈ Ioo (1 - ε₃) (1 + ε₃) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hslice_ut : TendstoUniformlyOn (fun j s ↦ u_seq j x s) (u_inf x) atTop
      (Ioo (1 - ε₃) (1 + ε₃)) := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
    ((Metric.tendstoUniformlyOn_iff.1 hu_lim) ε hε).mono fun _ hj s hs ↦
      hj (x, s) ⟨ball_subset_closedBall hx, Ioo_subset_Icc_self hs⟩
  have hslice_vt : TendstoUniformlyOn (fun j s ↦ deriv (u_seq j x) s) (fun s ↦ v_t (x, s)) atTop
      (Ioo (1 - ε₃) (1 + ε₃)) := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
    ((Metric.tendstoUniformlyOn_iff.1 hvt_lim) ε hε).mono fun _ hj s hs ↦
      hj (x, s) ⟨ball_subset_closedBall hx, Ioo_subset_Icc_self hs⟩
  have hdt := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hslice_vt
    (Eventually.of_forall fun j s hs ↦
      ((hu_reg j).differentiableAt_time (ball_subset_ball hR1.le hx)
        (Ioo_subset_Icc_self hs)).hasDerivAt)
    (fun s hs ↦ hslice_ut.tendsto_at hs) ht_oo
  have hcd2 : ContDiffOn ℝ 2 (fun y ↦ u_inf y t) (ball 0 R) := by
    have hdiff0 : DifferentiableOn ℝ (fun y ↦ u_inf y t) (ball 0 R) := fun y hy ↦
      (hsp_eq t ht y hy).1.differentiableAt.differentiableWithinAt
    have hdiff1 : DifferentiableOn ℝ (fderiv ℝ (fun y ↦ u_inf y t)) (ball 0 R) := fun y hy ↦
      ((hsp_eq t ht y hy).2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy)
          hf1)).differentiableAt.differentiableWithinAt
    have hc2 : ContinuousOn (fderiv ℝ (fderiv ℝ (fun y ↦ u_inf y t))) (ball 0 R) := by
      have hcont_v2 : ContinuousOn (fun y ↦ v₂ (y, t)) (ball 0 R) :=
        hv₂_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
          ⟨ball_subset_closedBall hy, ht₃⟩
      exact hcont_v2.congr fun y hy ↦
        ((hsp_eq t ht y hy).2.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hf1)).fderiv
    have hcd1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fderiv ℝ (fun y ↦ u_inf y t)) (ball 0 R) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
        ⟨hdiff1, fun h ↦ by simp at h, contDiffOn_zero.2 hc2⟩
    exact (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨hdiff0, fun h ↦ by simp at h, hcd1⟩
  exact ⟨hf1 x hx, hfd2_u.fderiv, hdt.differentiableAt, hdt.deriv,
    hcd2.contDiffAt (isOpen_ball.mem_nhds hx)⟩

/-! ### Section 4: Stage Helpers and Shifted Cylinder Limit -/

private lemma shifted_c0_subseq {N : ℕ} {α M B_x B_t ε₃ ε₂ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hBx : 0 ≤ B_x) (hBt : 0 ≤ B_t)
    (hε₃_pos : 0 < ε₃) (hε₃₂ : ε₃ < ε₂) (hε₃_le : ε₃ ≤ 1 / 3)
    {u : Euc N → ℝ → ℝ} (hu_cont_all : ContinuousOn (Function.uncurry u) (closedBall 0 1 ×ˢ Ici 0))
    (hu_bdd : ∀ x ∈ closedBall (0 : Euc N) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ ball (0 : Euc N) 1, ∀ t > 0, ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (hut : ∀ x ∈ ball (0 : Euc N) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t)
    (t_seq : ℕ → ℝ) (k₀ : ℕ) (ht_ge1 : ∀ k, k₀ ≤ k → 1 ≤ t_seq k)
    (hu_reg_shift : ∀ τ ≥ (1 : ℝ),
      IsParabolicC21On (ball 0 1) (Icc (1 - ε₂) (1 + ε₂)) (fun x t ↦ u x (t + τ - 1))) :
    ∃ u_inf : Euc N → ℝ → ℝ,
      ContinuousOn (Function.uncurry u_inf) (closedBall 0 1 ×ˢ Icc (1 - ε₃) (1 + ε₃)) ∧
      ∃ τ₁ : ℕ → ℕ, StrictMono τ₁ ∧ (∀ j, k₀ ≤ τ₁ j) ∧
      TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ u p.1 (p.2 + t_seq (τ₁ j) - 1))
        (Function.uncurry u_inf) atTop (closedBall 0 1 ×ˢ Icc (1 - ε₃) (1 + ε₃)) := by
  rcases hα with ⟨hα0, hα1⟩
  let I₃ : Set ℝ := Icc (1 - ε₃) (1 + ε₃)
  let I₂ : Set ℝ := Icc (1 - ε₂) (1 + ε₂)
  have hI₃₂ : I₃ ⊆ I₂ := fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let K₀ : Set (Euc N × ℝ) := closedBall 0 1 ×ˢ I₃
  have hK₀_cpct : IsCompact K₀ := (isCompact_closedBall (0 : Euc N) 1).prod isCompact_Icc
  let u_shift (k : ℕ) (x : Euc N) (t : ℝ) : ℝ := u x (t + t_seq k - 1)
  let τ₀ (k : ℕ) : ℕ := k + k₀
  have hτ₀_sm : StrictMono τ₀ := fun _ _ hab ↦ Nat.add_lt_add_right hab k₀
  have hk_add (k : ℕ) : k₀ ≤ τ₀ k := Nat.le_add_left k₀ k
  let ρ_u (d : ℝ) : ℝ := B_x * 2 ^ (1 - α) * d ^ α +
    B_t * (max 1 (1 + ε₃ - (1 - ε₃))) ^ (1 - α / 2) * d ^ (α / 2)
  have hρ_u_tend : Tendsto ρ_u (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ ↦ B_x * 2 ^ (1 - α) * d ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).tendsto 0).const_mul
          (B_x * 2 ^ (1 - α))
    have h2 : Tendsto
        (fun d : ℝ ↦ B_t * (max 1 (1 + ε₃ - (1 - ε₃))) ^ (1 - α / 2) * d ^ (α / 2))
        (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by positivity : (α / 2) ≠ 0)] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ α / 2)).tendsto 0).const_mul
          (B_t * (max 1 (1 + ε₃ - (1 - ε₃))) ^ (1 - α / 2))
    simpa [ρ_u] using h1.add h2
  have hu_bdd_K₀ (k : ℕ) (p : Euc N × ℝ) (hp : p ∈ K₀) : ‖u_shift (τ₀ k) p.1 p.2‖ ≤ M := by
    rw [Real.norm_eq_abs]
    have ⟨hp2_lo, _⟩ := hp.2
    exact hu_bdd p.1 hp.1 _ (by linarith [ht_ge1 _ (hk_add k), hε₃_le])
  have hu_mod_K₀ (k : ℕ) (p : Euc N × ℝ) (hp : p ∈ K₀) (q : Euc N × ℝ) (hq : q ∈ K₀) :
      ‖u_shift (τ₀ k) p.1 p.2 - u_shift (τ₀ k) q.1 q.2‖ ≤ ρ_u (dist p q) := by
    have hts := ht_ge1 _ (hk_add k)
    have hmap_cont : Continuous (fun r : Euc N × ℝ ↦ (r.1, r.2 + t_seq (τ₀ k) - 1)) :=
      continuous_fst.prodMk ((continuous_snd.add continuous_const).sub continuous_const)
    have hu_cont : ContinuousOn (Function.uncurry (u_shift (τ₀ k))) K₀ :=
      hu_cont_all.comp hmap_cont.continuousOn fun r hr ↦ by
        have ⟨hr2_lo, _⟩ := hr.2
        exact ⟨hr.1, Set.mem_Ici.2 (by linarith)⟩
    have hdt_fn (x : Euc N) (t : ℝ) :
        deriv (u_shift (τ₀ k) x) t = deriv (u x) (t + t_seq (τ₀ k) - 1) := by
      have heq : u_shift (τ₀ k) x = fun s ↦ u x (s + (t_seq (τ₀ k) - 1)) :=
        funext fun s ↦ by dsimp [u_shift]; ring_nf
      rw [heq, deriv_comp_add_const, add_sub_assoc]
    have hu_h := parabolic_holder_of_bounded_derivs ⟨hα0, hα1⟩
      (by linarith : 1 - ε₃ ≤ 1 + ε₃) hBx hBt hu_cont
      ((hu_reg_shift _ hts).mono Subset.rfl hI₃₂)
      (fun x hx t ht ↦ by
        have ⟨ht_lo, _⟩ := ht
        exact hgrad x hx _ (by linarith))
      (fun x hx t ht ↦ by
        have ⟨ht_lo, _⟩ := ht
        rw [hdt_fn x t]; exact hut x hx _ (by linarith))
      hp.1 hq.1 hp.2 hq.2
    have hd₁ : ‖p.1 - q.1‖ ^ α ≤ dist p q ^ α :=
      Real.rpow_le_rpow (norm_nonneg _)
        ((dist_eq_norm p.1 q.1).symm.trans_le (dist_fst_le' p q)) hα0.le
    have hd₂ : |p.2 - q.2| ^ (α / 2) ≤ dist p q ^ (α / 2) :=
      Real.rpow_le_rpow (abs_nonneg _)
        ((Real.dist_eq p.2 q.2).symm.trans_le (dist_snd_le' p q)) (by positivity)
    rw [Real.norm_eq_abs]; refine hu_h.trans ?_
    dsimp only [ρ_u]; gcongr
  obtain ⟨u_inf_u, hu_inf_cont, ρ_A, hρA_sm, hu_A_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_proper hK₀_cpct hu_bdd_K₀ hρ_u_tend hu_mod_K₀
  refine ⟨fun x t ↦ u_inf_u (x, t), hu_inf_cont, τ₀ ∘ ρ_A, hτ₀_sm.comp hρA_sm,
    fun j ↦ hk_add (ρ_A j), Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  exact ((Metric.tendstoUniformlyOn_iff.1 hu_A_unif) ε hε).mono fun j hj p hp ↦ hj p hp

private lemma refine_interior_and_f {N : ℕ} {α ε₀ H M B_g C_H ε₁ ε₃ ε₂ R_m M_m : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2With α ε₀ H f)
    {u : Euc N → ℝ → ℝ} (hM : 0 < M) (hBg_nn : 0 ≤ B_g) (hCH_nn : 0 ≤ C_H)
    (hR : R_m ∈ Ioo (0 : ℝ) 1) (hε₁ : 0 < ε₁) (hε₁₃ : ε₁ < ε₃) (hε₃₂ : ε₃ < ε₂)
    (hε₁_le0 : ε₁ ≤ ε₀ / 4) (_hε₁_half : ε₁ ≤ 1 / 4) (hε₂_half : ε₂ ≤ 1 / 2)
    (hMm_pos : 0 < M_m)
    (hBf_ex : ∀ M' > 0, ∃ B_f ≥ 0, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (-M') M', ∀ t > 0,
      |f r s t| ≤ B_f)
    (hu_bdd : ∀ x ∈ closedBall (0 : Euc N) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hg_bdd : ∀ x ∈ ball (0 : Euc N) 1, ∀ t > 0, |f ‖x‖ (u x t) t| ≤ B_g)
    (t_seq : ℕ → ℝ) (k₀ : ℕ) (ht_ge1 : ∀ k, k₀ ≤ k → 1 ≤ t_seq k)
    (h_rhs : ∀ τ ≥ (1 : ℝ),
      let u_τ := fun (x : Euc N) (t : ℝ) ↦ u x (t + τ - 1)
      let g_τ := fun (x : Euc N) (t : ℝ) ↦ deriv (u_τ x) t - Δ (fun y ↦ u_τ y t) x
      IsParabolicC21On (ball 0 1) (Icc (1 - ε₂) (1 + ε₂)) u_τ ∧
      (∀ x ∈ ball (0 : Euc N) 1, ∀ t ∈ Icc (1 - ε₂) (1 + ε₂),
        g_τ x t = f ‖x‖ (u_τ x t) (t + τ - 1)) ∧
      (∀ x₁ ∈ ball (0 : Euc N) 1, ∀ x₂ ∈ ball (0 : Euc N) 1,
        ∀ t₁ ∈ Icc (1 - ε₂) (1 + ε₂), ∀ t₂ ∈ Icc (1 - ε₂) (1 + ε₂),
          |g_τ x₁ t₁ - g_τ x₂ t₂| ≤ C_H * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2))))
    (τ : ℕ → ℕ) (hτ_ge : ∀ j, k₀ ≤ τ j) :
    let I₁ := Icc (1 - ε₁) (1 + ε₁)
    let I₃ := Icc (1 - ε₃) (1 + ε₃)
    let u_shift := fun (k : ℕ) (x : Euc N) (t : ℝ) ↦ u x (t + t_seq k - 1)
    let clampedF := fun (k : ℕ) (p : ℝ × ℝ × ℝ) ↦ f (clampUnit k p.1) p.2.1 (p.2.2 + t_seq k - 1)
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      (∃ v₁ : Euc N × ℝ → (Euc N →L[ℝ] ℝ), ContinuousOn v₁ (closedBall 0 R_m ×ˢ I₃) ∧
        TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦
          fderiv ℝ (fun y ↦ u_shift ((τ ∘ ρ) j) y p.2) p.1) v₁ atTop (closedBall 0 R_m ×ˢ I₃)) ∧
      (∃ v₂ : Euc N × ℝ → (Euc N →L[ℝ] Euc N →L[ℝ] ℝ), ContinuousOn v₂ (closedBall 0 R_m ×ˢ I₃) ∧
        TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ u_shift ((τ ∘ ρ) j) y p.2)) p.1) v₂ atTop
          (closedBall 0 R_m ×ˢ I₃)) ∧
      (∃ v_t : Euc N × ℝ → ℝ, ContinuousOn v_t (closedBall 0 R_m ×ˢ I₃) ∧
        TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ deriv (u_shift ((τ ∘ ρ) j) p.1) p.2)
          v_t atTop (closedBall 0 R_m ×ˢ I₃)) ∧
      (∃ g : ℝ × ℝ × ℝ → ℝ, ContinuousOn g (Icc 0 1 ×ˢ (Icc 0 M_m ×ˢ I₁)) ∧
        TendstoUniformlyOn (fun j p ↦ clampedF ((τ ∘ ρ) j) p)
          g atTop (Icc 0 1 ×ˢ (Icc 0 M_m ×ˢ I₁))) := by
  obtain ⟨hα0, hα1, hε₀, hH, hf2_ineq⟩ := hf2
  let I₁ : Set ℝ := Icc (1 - ε₁) (1 + ε₁)
  let I₃ : Set ℝ := Icc (1 - ε₃) (1 + ε₃)
  let u_shift (k : ℕ) (x : Euc N) (t : ℝ) : ℝ := u x (t + t_seq k - 1)
  let clampedF (k : ℕ) (p : ℝ × ℝ × ℝ) : ℝ := f (clampUnit k p.1) p.2.1 (p.2.2 + t_seq k - 1)
  obtain ⟨C_int, hC_int, h_int⟩ := inhomogeneous_heat_interior_c2alpha_bounds ⟨hα0, hα1⟩
    hR (hε₁.trans hε₁₃) hε₃₂ hM.le hBg_nn hCH_nn
  have hint_k (k : ℕ) (hk : k₀ ≤ k) :
      (∀ x ∈ closedBall (0 : Euc N) R_m, ∀ t ∈ I₃,
        ‖fderiv ℝ (fun y ↦ u_shift k y t) x‖ ≤ C_int ∧
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ u_shift k y t)) x‖ ≤ C_int ∧
        |deriv (u_shift k x) t| ≤ C_int) ∧
      (∀ x₁ ∈ closedBall (0 : Euc N) R_m, ∀ x₂ ∈ closedBall (0 : Euc N) R_m,
        ∀ t₁ ∈ I₃, ∀ t₂ ∈ I₃,
          ‖fderiv ℝ (fun y ↦ u_shift k y t₁) x₁ -
              fderiv ℝ (fun y ↦ u_shift k y t₂) x₂‖ ≤
            C_int * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) ∧
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u_shift k y t₁)) x₁ -
              fderiv ℝ (fderiv ℝ (fun y ↦ u_shift k y t₂)) x₂‖ ≤
            C_int * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2)) ∧
          |deriv (u_shift k x₁) t₁ - deriv (u_shift k x₂) t₂| ≤
            C_int * (‖x₁ - x₂‖ ^ α + |t₁ - t₂| ^ (α / 2))) := by
    obtain ⟨hu_reg, hpde, h_hol⟩ := h_rhs (t_seq k) (ht_ge1 k hk)
    exact h_int hu_reg (fun _ _ _ _ ↦ rfl)
      (fun x hx t ht ↦ hu_bdd x (ball_subset_closedBall hx) _
        (by linarith [ht.1, ht_ge1 k hk, hε₂_half]))
      (fun x hx t ht ↦ by
        have hp := hpde x hx t ht
        dsimp only at hp
        rw [hp]
        exact hg_bdd x hx _ (by linarith [ht.1, ht_ge1 k hk, hε₂_half]))
      h_hol
  let K_R : Set (Euc N × ℝ) := closedBall 0 R_m ×ˢ I₃
  have hK_R_cpct : IsCompact K_R := (isCompact_closedBall (0 : Euc N) R_m).prod isCompact_Icc
  let ρ₀ (r : ℝ) : ℝ := C_int * (r ^ α + r ^ (α / 2))
  have hρ₀_tend : Tendsto ρ₀ (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using
        (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).tendsto 0
    have h2 : Tendsto (fun r : ℝ ↦ r ^ (α / 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by positivity : (α / 2) ≠ 0)] using
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ α / 2)).tendsto 0
    simpa [ρ₀] using (h1.add h2).const_mul C_int
  have hmod_le (p q : Euc N × ℝ) :
      C_int * (‖p.1 - q.1‖ ^ α + |p.2 - q.2| ^ (α / 2)) ≤ ρ₀ (dist p q) := by
    have hd₁ : ‖p.1 - q.1‖ ^ α ≤ dist p q ^ α :=
      Real.rpow_le_rpow (norm_nonneg _)
        ((dist_eq_norm p.1 q.1).symm.trans_le (dist_fst_le' p q)) hα0.le
    have hd₂ : |p.2 - q.2| ^ (α / 2) ≤ dist p q ^ (α / 2) :=
      Real.rpow_le_rpow (abs_nonneg _)
        ((Real.dist_eq p.2 q.2).symm.trans_le (dist_snd_le' p q)) (by positivity)
    dsimp only [ρ₀]; exact mul_le_mul_of_nonneg_left (add_le_add hd₁ hd₂) hC_int
  obtain ⟨v₁, hv₁_cont, ρ₁, hρ₁_sm, hv₁_unif⟩ := exists_subseq_tendstoUniformlyOn_proper hK_R_cpct
    (F := fun j (p : Euc N × ℝ) ↦ fderiv ℝ (fun y ↦ u_shift (τ j) y p.2) p.1) (B := C_int)
    (fun j p hp ↦ ((hint_k _ (hτ_ge j)).1 p.1 hp.1 p.2 hp.2).1) hρ₀_tend
    (fun j p hp q hq ↦ ((hint_k _ (hτ_ge j)).2 p.1 hp.1 q.1 hq.1 p.2 hp.2 q.2 hq.2).1.trans
      (hmod_le p q))
  obtain ⟨v₂, hv₂_cont, ρ₂, hρ₂_sm, hv₂_unif⟩ := exists_subseq_tendstoUniformlyOn_proper hK_R_cpct
    (F := fun j (p : Euc N × ℝ) ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u_shift (τ (ρ₁ j)) y p.2)) p.1)
    (B := C_int)
    (fun j p hp ↦ ((hint_k _ (hτ_ge (ρ₁ j))).1 p.1 hp.1 p.2 hp.2).2.1) hρ₀_tend
    (fun j p hp q hq ↦ ((hint_k _ (hτ_ge (ρ₁ j))).2 p.1 hp.1 q.1 hq.1 p.2 hp.2 q.2 hq.2).2.1.trans
      (hmod_le p q))
  obtain ⟨v_t, hvt_cont, ρ₃, hρ₃_sm, hvt_unif⟩ := exists_subseq_tendstoUniformlyOn_proper hK_R_cpct
    (F := fun j (p : Euc N × ℝ) ↦ deriv (u_shift (τ (ρ₁ (ρ₂ j))) p.1) p.2) (B := C_int)
    (fun j p hp ↦ by
      rw [Real.norm_eq_abs]; exact ((hint_k _ (hτ_ge _)).1 p.1 hp.1 p.2 hp.2).2.2)
    hρ₀_tend
    (fun j p hp q hq ↦ by
      rw [Real.norm_eq_abs]
      exact ((hint_k _ (hτ_ge _)).2 p.1 hp.1 q.1 hq.1 p.2 hp.2 q.2 hq.2).2.2.trans (hmod_le p q))
  set τ' := τ ∘ ρ₁ ∘ ρ₂ ∘ ρ₃
  have hτ'_ge (j : ℕ) : k₀ ≤ τ' j := hτ_ge _
  let Q_m : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 M_m ×ˢ I₁)
  have hQ_m_cpct : IsCompact Q_m := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B_f, _hBf_nn, hBf_b⟩ := hBf_ex M_m hMm_pos
  obtain ⟨L_m, hLm_nn, hLip_m⟩ := hf1 M_m hMm_pos
  let ρ_f (d : ℝ) : ℝ := H * (d ^ α + d ^ (α / 2)) + L_m * d
  have hρ_f_tend : Tendsto ρ_f (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ ↦ d ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using
        (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).tendsto 0
    have h2 : Tendsto (fun d : ℝ ↦ d ^ (α / 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by positivity : (α / 2) ≠ 0)] using
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ α / 2)).tendsto 0
    have h3 : Tendsto (fun d : ℝ ↦ L_m * d) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.const_mul L_m).tendsto 0
    simpa [ρ_f] using ((h1.add h2).const_mul H).add h3
  have hf_bdd_Qm (j : ℕ) (p : ℝ × ℝ × ℝ) (hp : p ∈ Q_m) : ‖clampedF (τ' j) p‖ ≤ B_f := by
    rw [Real.norm_eq_abs]
    have ⟨hp21_lo, hp21_hi⟩ := hp.2.1
    have ⟨hp22_lo, _⟩ := hp.2.2
    exact hBf_b _ (clampUnit_mem_Ioo _ p.1) p.2.1 ⟨by linarith, hp21_hi⟩ _
      (by linarith [ht_ge1 _ (hτ'_ge j)])
  have hf_mod_Qm (j : ℕ) (p : ℝ × ℝ × ℝ) (hp : p ∈ Q_m) (q : ℝ × ℝ × ℝ) (hq : q ∈ Q_m) :
      ‖clampedF (τ' j) p - clampedF (τ' j) q‖ ≤ ρ_f (dist p q) := by
    set k := τ' j
    have ht_ge : 1 ≤ t_seq k := ht_ge1 k (hτ'_ge j)
    have hr₁ := clampUnit_mem_Ioo k p.1
    have hr₂ := clampUnit_mem_Ioo k q.1
    have ⟨hp21_lo, hp21_hi⟩ := hp.2.1
    have ⟨hp22_lo, hp22_hi⟩ := hp.2.2
    have ⟨hq21_lo, hq21_hi⟩ := hq.2.1
    have ⟨hq22_lo, hq22_hi⟩ := hq.2.2
    have ht₁_Icc : p.2.2 + t_seq k - 1 ∈ Icc (max 0 (t_seq k - ε₀)) (t_seq k + ε₀) :=
      ⟨max_le (by linarith) (by linarith), by linarith⟩
    have ht₂_Icc : q.2.2 + t_seq k - 1 ∈ Icc (max 0 (t_seq k - ε₀)) (t_seq k + ε₀) :=
      ⟨max_le (by linarith) (by linarith), by linarith⟩
    have hf2_b : |f (clampUnit k p.1) p.2.1 (p.2.2 + t_seq k - 1) -
        f (clampUnit k q.1) p.2.1 (q.2.2 + t_seq k - 1)| ≤
        H * (|clampUnit k p.1 - clampUnit k q.1| ^ α + |p.2.2 - q.2.2| ^ (α / 2)) := by
      have hts : |(p.2.2 + t_seq k - 1) - (q.2.2 + t_seq k - 1)| = |p.2.2 - q.2.2| := by ring_nf
      rw [← hts]
      rcases eq_or_lt_of_le hp21_lo with hs0 | hs_pos
      · rw [← hs0]
        exact satisfiesF2With_at_zero hf1 ⟨hα0, hα1, hε₀, hH, hf2_ineq⟩ (by linarith)
          hr₁ hr₂ ht₁_Icc ht₂_Icc
      · exact hf2_ineq (t_seq k) (by linarith) p.2.1 hs_pos (clampUnit k p.1) hr₁
          (clampUnit k q.1) hr₂ _ ht₁_Icc _ ht₂_Icc
    have hf1_b := hLip_m (clampUnit k q.1) hr₂
      p.2.1 ⟨by linarith, hp21_hi⟩
      q.2.1 ⟨by linarith, hq21_hi⟩
      (q.2.2 + t_seq k - 1) (by linarith)
    have hd₁ : |clampUnit k p.1 - clampUnit k q.1| ^ α ≤ dist p q ^ α :=
      Real.rpow_le_rpow (abs_nonneg _)
        ((abs_clampUnit_sub_le k p.1 q.1).trans
          ((Real.dist_eq p.1 q.1).symm.trans_le (dist_fst_le' p q))) hα0.le
    have hd₂ : |p.2.2 - q.2.2| ^ (α / 2) ≤ dist p q ^ (α / 2) :=
      Real.rpow_le_rpow (abs_nonneg _)
        ((Real.dist_eq p.2.2 q.2.2).symm.trans_le
          ((dist_snd_le' p.2 q.2).trans (dist_snd_le' p q)))
        (by positivity)
    have hd₃ : |p.2.1 - q.2.1| ≤ dist p q :=
      (Real.dist_eq p.2.1 q.2.1).symm.trans_le ((dist_fst_le' p.2 q.2).trans (dist_snd_le' p q))
    rw [Real.norm_eq_abs]; change |clampedF k p - clampedF k q| ≤ ρ_f (dist p q)
    have htri := abs_sub_le (clampedF k p) (f (clampUnit k q.1) p.2.1 (q.2.2 + t_seq k - 1))
      (clampedF k q)
    dsimp only [ρ_f]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hd₁ hd₂) hH,
      mul_le_mul_of_nonneg_left hd₃ hLm_nn]
  obtain ⟨g_m, hgm_cont, ρ₄, hρ₄_sm, hgm_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_proper hQ_m_cpct hf_bdd_Qm hρ_f_tend hf_mod_Qm
  refine ⟨ρ₁ ∘ ρ₂ ∘ ρ₃ ∘ ρ₄, hρ₁_sm.comp (hρ₂_sm.comp (hρ₃_sm.comp hρ₄_sm)), ?_⟩
  exact ⟨⟨v₁, hv₁_cont, tendstoUniformlyOn_comp_strictMono (hρ₂_sm.comp (hρ₃_sm.comp hρ₄_sm))
      hv₁_unif⟩,
    ⟨v₂, hv₂_cont, tendstoUniformlyOn_comp_strictMono (hρ₃_sm.comp hρ₄_sm) hv₂_unif⟩,
    ⟨v_t, hvt_cont, tendstoUniformlyOn_comp_strictMono hρ₄_sm hvt_unif⟩,
    ⟨g_m, hgm_cont, hgm_unif⟩⟩

/-- **Shifted reaction-diffusion cylinder limit** (repaired Appendix Lemma 5.3, `main.tex` lines
763–849):
for any `t_seq → ∞`, there exist `ε₁ ∈ (0, 1)`, a subsequence `σ`, a limiting solution
`u_inf ∈ C^{2,1}(B_1(0) × [1 - ε₁, 1 + ε₁]) ∩ C(\overline{B_1(0)} × [1 - ε₁, 1 + ε₁])`,
and a limiting nonlinearity `f_inf` satisfying `(F1)` such that `u_{σ(j)} → u_inf` uniformly on
`closedBall 0 1 × [1 - ε₁, 1 + ε₁]` and in `C^{2,1}` on every compact interior cylinder
`closedBall 0 R × [1 - ε₁, 1 + ε₁]` (`R ∈ (0, 1)`), while `f_{σ(j)} → f_inf` uniformly on
`(0, 1) × (0, M'] × [1 - ε₁, 1 + ε₁]` for every `M' > 0`. -/
theorem exists_subseq_shifted_reactionDiffusion_limit {N : ℕ} (hN : 1 ≤ N)
    {M B_x B_t : ℝ} (hM : 0 < M) (hBx : 0 ≤ B_x) (hBt : 0 ≤ B_t)
    {f : ℝ → ℝ → ℝ → ℝ} (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (hut : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t)
    (t_seq : ℕ → ℝ) (ht_seq : Filter.Tendsto t_seq Filter.atTop Filter.atTop) :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ u_inf : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, ∃ f_inf : ℝ → ℝ → ℝ → ℝ,
        IsParabolicC21On (Metric.ball 0 1) (Set.Icc (1 - ε₁) (1 + ε₁)) u_inf ∧
        ContinuousOn (Function.uncurry u_inf)
          (Metric.closedBall 0 1 ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), u_inf x t = 0) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), 0 ≤ u_inf x t ∧ |u_inf x t| ≤ M) ∧
        TendstoUniformlyOn (fun j (p : EuclideanSpace ℝ (Fin N) × ℝ) ↦
            u p.1 (p.2 + t_seq (σ j) - 1))
          (Function.uncurry u_inf) Filter.atTop
          (Metric.closedBall 0 1 ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
        (∀ R ∈ Set.Ioo (0 : ℝ) 1,
          TendstoUniformlyOn (fun j (p : EuclideanSpace ℝ (Fin N) × ℝ) ↦
              fderiv ℝ (fun y ↦ u y (p.2 + t_seq (σ j) - 1)) p.1)
            (fun p ↦ fderiv ℝ (fun y ↦ u_inf y p.2) p.1) Filter.atTop
            (Metric.closedBall 0 R ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
          TendstoUniformlyOn (fun j (p : EuclideanSpace ℝ (Fin N) × ℝ) ↦
              fderiv ℝ (fderiv ℝ (fun y ↦ u y (p.2 + t_seq (σ j) - 1))) p.1)
            (fun p ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u_inf y p.2)) p.1) Filter.atTop
            (Metric.closedBall 0 R ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
          TendstoUniformlyOn (fun j (p : EuclideanSpace ℝ (Fin N) × ℝ) ↦
              deriv (u p.1) (p.2 + t_seq (σ j) - 1))
            (fun p ↦ deriv (u_inf p.1) p.2) Filter.atTop
            (Metric.closedBall 0 R ×ˢ Set.Icc (1 - ε₁) (1 + ε₁))) ∧
        (∀ M' > 0,
          TendstoUniformlyOn (fun j (p : ℝ × ℝ × ℝ) ↦
              f p.1 p.2.1 (p.2.2 + t_seq (σ j) - 1))
            (fun p ↦ f_inf p.1 p.2.1 p.2.2) Filter.atTop
            (Set.Ioo 0 1 ×ˢ (Set.Ioc 0 M' ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)))) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
            deriv (u_inf x) t - Δ (fun y ↦ u_inf y t) x = f_inf ‖x‖ (u_inf x t) t) ∧
        (∀ M' > 0, ∃ L_inf ≥ 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          ∀ s₁ ∈ Set.Icc (-M') M', ∀ s₂ ∈ Set.Icc (-M') M',
          ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
            |f_inf r s₁ t - f_inf r s₂ t| ≤ L_inf * |s₁ - s₂|) ∧
        ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f_inf p.1 p.2.1 p.2.2)
          (Set.Ioo 0 1 ×ˢ (Set.univ ×ˢ Set.Icc (1 - ε₁) (1 + ε₁))) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          ∀ s ≥ 0, Filter.Tendsto (fun j ↦ f r s (t + t_seq (σ j) - 1))
            Filter.atTop (𝓝 (f_inf r s t))) := by
  rcases hf2 with ⟨α, ε₀, H, hα0, hα1, hε₀, hH, hf2_ineq⟩
  have hf2W : SatisfiesF2With α ε₀ H f := ⟨hα0, hα1, hε₀, hH, hf2_ineq⟩
  set ε₁ : ℝ := min (ε₀ / 4) (1 / 4)
  set ε₃ : ℝ := min (ε₀ / 3) (1 / 3)
  set ε₂ : ℝ := min (ε₀ / 2) (1 / 2)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_lt1 : ε₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε₁_le0 : ε₁ ≤ ε₀ / 4 := min_le_left _ _
  have hε₁_half : ε₁ ≤ 1 / 4 := min_le_right _ _
  have hε₃_le : ε₃ ≤ 1 / 3 := min_le_right _ _
  have hε₂_le : ε₂ ≤ ε₀ / 2 := min_le_left _ _
  have hε₂_half : ε₂ ≤ 1 / 2 := min_le_right _ _
  have hε₁₃ : ε₁ < ε₃ :=
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by norm_num))
  have hε₃₂ : ε₃ < ε₂ :=
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by norm_num))
  have hε₃_pos : 0 < ε₃ := hε₁_pos.trans hε₁₃
  have hε₂_pos : 0 < ε₂ := hε₃_pos.trans hε₃₂
  let I₁ : Set ℝ := Icc (1 - ε₁) (1 + ε₁)
  let I₃ : Set ℝ := Icc (1 - ε₃) (1 + ε₃)
  let I₂ : Set ℝ := Icc (1 - ε₂) (1 + ε₂)
  have hI₁₃ : I₁ ⊆ I₃ := fun _ ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩
  have hI₃₂ : I₃ ⊆ I₂ := fun _ ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (ht_seq.eventually (Ici_mem_atTop (1 : ℝ)))
  obtain ⟨⟨B_g, hBg_nn, hBg⟩, hBf_ex⟩ := exists_ReactionDiffusion_rhs_bound hN hf1 hf2W hu_sol
    hu_pos hM hu_bdd hBt hut
  obtain ⟨C_H, hCH_nn, h_rhs⟩ := parabolic_rhs_holder_shifted hN hf1 hf2W hu_sol hu_pos hM
    hBx hBt hu_bdd hgrad hut hε₂_pos hε₂_le hε₂_half
  have ht_ge1 (k : ℕ) (hk : k₀ ≤ k) : 1 ≤ t_seq k := hk₀ k hk
  obtain ⟨u_inf, hu_inf_cont, τ₁, hτ₁_sm, hτ₁_ge, hu_τ₁_unif⟩ := shifted_c0_subseq ⟨hα0, hα1⟩
    hBx hBt hε₃_pos hε₃₂ hε₃_le hu_sol.continuousOn_closedBall hu_bdd hgrad hut t_seq k₀ ht_ge1
    fun τ hτ ↦ (h_rhs τ hτ).1
  let u_shift (k : ℕ) (x : Euc N) (t : ℝ) : ℝ := u x (t + t_seq k - 1)
  let clampedF (k : ℕ) (p : ℝ × ℝ × ℝ) : ℝ := f (clampUnit k p.1) p.2.1 (p.2.2 + t_seq k - 1)
  let R_m (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2)
  have hR_m (m : ℕ) : R_m m ∈ Ioo (0 : ℝ) 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith)), sub_lt_self 1 (by positivity)⟩
  let M_m (m : ℕ) : ℝ := (m : ℝ) + 1
  have hM_m (m : ℕ) : 0 < M_m m := by dsimp [M_m]; positivity
  let P (m : ℕ) (τ : ℕ → ℕ) : Prop :=
    (∃ v₁ : Euc N × ℝ → (Euc N →L[ℝ] ℝ),
      ContinuousOn v₁ (closedBall 0 (R_m m) ×ˢ I₃) ∧
      TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦
        fderiv ℝ (fun y ↦ u_shift (τ j) y p.2) p.1) v₁ atTop (closedBall 0 (R_m m) ×ˢ I₃)) ∧
    (∃ v₂ : Euc N × ℝ → (Euc N →L[ℝ] Euc N →L[ℝ] ℝ),
      ContinuousOn v₂ (closedBall 0 (R_m m) ×ˢ I₃) ∧
      TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦
        fderiv ℝ (fderiv ℝ (fun y ↦ u_shift (τ j) y p.2)) p.1) v₂ atTop
        (closedBall 0 (R_m m) ×ˢ I₃)) ∧
    (∃ v_t : Euc N × ℝ → ℝ,
      ContinuousOn v_t (closedBall 0 (R_m m) ×ˢ I₃) ∧
      TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ deriv (u_shift (τ j) p.1) p.2)
        v_t atTop (closedBall 0 (R_m m) ×ˢ I₃)) ∧
    (∃ g : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn g (Icc 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁)) ∧
      TendstoUniformlyOn (fun j p ↦ clampedF (τ j) p)
        g atTop (Icc 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁)))
  have hrefine (m : ℕ) (τ : ℕ → ℕ) (_hτ : StrictMono τ) (hτ_ge : ∀ j, k₀ ≤ τ j) :
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P m (τ ∘ ρ) :=
    refine_interior_and_f hf1 hf2W hM hBg_nn hCH_nn (hR_m m) hε₁_pos hε₁₃ hε₃₂
      hε₁_le0 hε₁_half hε₂_half (hM_m m) hBf_ex hu_bdd
      (fun x hx t ht ↦ hu_sol.pde_eq hx ht ▸ hBg x hx t ht) t_seq k₀ ht_ge1 h_rhs τ hτ_ge
  have hsub (m : ℕ) (τ ψ : ℕ → ℕ) (_hτ : StrictMono τ) (hψ : StrictMono ψ) (hP : P m τ) :
      P m (τ ∘ ψ) := by
    rcases hP with ⟨⟨v₁, hc₁, hu₁⟩, ⟨v₂, hc₂, hu₂⟩, ⟨v_t, hct, hut'⟩, ⟨g_m, hcg, hug⟩⟩
    exact ⟨⟨v₁, hc₁, tendstoUniformlyOn_comp_strictMono hψ hu₁⟩,
      ⟨v₂, hc₂, tendstoUniformlyOn_comp_strictMono hψ hu₂⟩,
      ⟨v_t, hct, tendstoUniformlyOn_comp_strictMono hψ hut'⟩,
      ⟨g_m, hcg, tendstoUniformlyOn_comp_strictMono hψ hug⟩⟩
  have hshift (m : ℕ) (τ : ℕ → ℕ) (n₀ : ℕ) (_hτ : StrictMono τ)
      (hP : P m (fun d ↦ τ (n₀ + d))) : P m τ := by
    rcases hP with ⟨⟨v₁, hc₁, hu₁⟩, ⟨v₂, hc₂, hu₂⟩, ⟨v_t, hct, hut'⟩, ⟨g_m, hcg, hug⟩⟩
    exact ⟨⟨v₁, hc₁, tendstoUniformlyOn_shift_nat n₀ hu₁⟩,
      ⟨v₂, hc₂, tendstoUniformlyOn_shift_nat n₀ hu₂⟩,
      ⟨v_t, hct, tendstoUniformlyOn_shift_nat n₀ hut'⟩,
      ⟨g_m, hcg, tendstoUniformlyOn_shift_nat n₀ hug⟩⟩
  obtain ⟨ψ, hψ_sm, hP_all⟩ := exists_diagonal_subseq τ₁ hτ₁_sm hτ₁_ge hrefine hsub hshift
  let σ : ℕ → ℕ := τ₁ ∘ ψ
  have hσ_sm : StrictMono σ := hτ₁_sm.comp hψ_sm
  have hσ_ge (j : ℕ) : k₀ ≤ σ j := hτ₁_ge (ψ j)
  have hu_unif_K₀ : TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ u p.1 (p.2 + t_seq (σ j) - 1))
      (Function.uncurry u_inf) atTop (closedBall 0 1 ×ˢ I₃) :=
    tendstoUniformlyOn_comp_strictMono hψ_sm hu_τ₁_unif
  have hu_unif_cl : TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ u p.1 (p.2 + t_seq (σ j) - 1))
      (Function.uncurry u_inf) atTop (closedBall 0 1 ×ˢ I₁) :=
    hu_unif_K₀.mono (Set.prod_mono Subset.rfl hI₁₃)
  have hu_shift_reg (j : ℕ) : IsParabolicC21On (ball 0 1) I₃ (u_shift (σ j)) :=
    (h_rhs (t_seq (σ j)) (ht_ge1 _ (hσ_ge j))).1.mono Subset.rfl hI₃₂
  have hm_derivs (m : ℕ) :
      (∀ x ∈ ball (0 : Euc N) (R_m m), ∀ t ∈ I₁,
        ContDiffAt ℝ 2 (fun y ↦ u_inf y t) x ∧ DifferentiableAt ℝ (u_inf x) t) ∧
      TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦
          fderiv ℝ (fun y ↦ u y (p.2 + t_seq (σ j) - 1)) p.1)
        (fun p ↦ fderiv ℝ (fun y ↦ u_inf y p.2) p.1) atTop (ball 0 (R_m m) ×ˢ I₁) ∧
      TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ u y (p.2 + t_seq (σ j) - 1))) p.1)
        (fun p ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u_inf y p.2)) p.1) atTop (ball 0 (R_m m) ×ˢ I₁) ∧
      TendstoUniformlyOn (fun j (p : Euc N × ℝ) ↦ deriv (u p.1) (p.2 + t_seq (σ j) - 1))
        (fun p ↦ deriv (u_inf p.1) p.2) atTop (ball 0 (R_m m) ×ˢ I₁) ∧
      (∃ v₁ v₂ v_t, ContinuousOn v₁ (closedBall 0 (R_m m) ×ˢ I₃) ∧
        ContinuousOn v₂ (closedBall 0 (R_m m) ×ˢ I₃) ∧
        ContinuousOn v_t (closedBall 0 (R_m m) ×ˢ I₃) ∧
        ∀ x ∈ ball (0 : Euc N) (R_m m), ∀ t ∈ I₁,
          fderiv ℝ (fun y ↦ u_inf y t) x = v₁ (x, t) ∧
          fderiv ℝ (fderiv ℝ (fun y ↦ u_inf y t)) x = v₂ (x, t) ∧
          deriv (u_inf x) t = v_t (x, t)) := by
    obtain ⟨⟨v₁, hc₁, hu₁⟩, ⟨v₂, hc₂, hu₂⟩, ⟨v_t, hct, hut'⟩, -⟩ := hP_all m
    have hlim := uniform_c21_limit_on_ball (hR_m m).1 hε₁_pos hε₁₃ hu_shift_reg (hR_m m).2
      (hu_unif_K₀.mono (Set.prod_mono (closedBall_subset_closedBall (hR_m m).2.le) Subset.rfl))
      hu₁ hu₂ hut' hc₂
    have hsub_ball : ball (0 : Euc N) (R_m m) ×ˢ I₁ ⊆ closedBall 0 (R_m m) ×ˢ I₃ :=
      Set.prod_mono ball_subset_closedBall hI₁₃
    have hdr_eq (j : ℕ) (p : Euc N × ℝ) :
        deriv (u_shift (σ j) p.1) p.2 = deriv (u p.1) (p.2 + t_seq (σ j) - 1) := by
      have heq : u_shift (σ j) p.1 = fun s ↦ u p.1 (s + (t_seq (σ j) - 1)) :=
        funext fun s ↦ by dsimp [u_shift]; ring_nf
      rw [heq, deriv_comp_add_const, add_sub_assoc]
    refine ⟨fun x hx t ht ↦ ⟨(hlim x hx t ht).2.2.2.2, (hlim x hx t ht).2.2.1⟩,
      (hu₁.mono hsub_ball).congr_right fun p hp ↦ (hlim p.1 hp.1 p.2 hp.2).1.symm,
      (hu₂.mono hsub_ball).congr_right fun p hp ↦ (hlim p.1 hp.1 p.2 hp.2).2.1.symm,
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
        ((Metric.tendstoUniformlyOn_iff.1 (hut'.mono hsub_ball)) ε hε).mono fun j hj p hp ↦ by
          rw [← hdr_eq j p]
          simpa only [(hlim p.1 hp.1 p.2 hp.2).2.2.2.1] using hj p hp),
      v₁, v₂, v_t, hc₁, hc₂, hct, fun x hx t ht ↦
        ⟨(hlim x hx t ht).1, (hlim x hx t ht).2.1, (hlim x hx t ht).2.2.2.1⟩⟩
  have h_ex_m (R : ℝ) (hR : R < 1) : ∃ m : ℕ, R < R_m m := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hR)
    refine ⟨m, ?_⟩
    dsimp [R_m]
    have hlt : 1 / ((m : ℝ) + 2) < 1 - R := by
      have h1 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      exact h1.trans_lt (by simpa using hm)
    linarith
  have hu_inf_c21 : IsParabolicC21On (ball 0 1) I₁ u_inf := by
    refine ⟨hu_inf_cont.mono (Set.prod_mono ball_subset_closedBall hI₁₃), fun x hx t ht ↦ ?_,
      fun x hx t ht ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨m, hm⟩ := h_ex_m ‖x‖ (mem_ball_zero_iff.1 hx)
      exact ((hm_derivs m).1 x (mem_ball_zero_iff.2 hm) t ht).1
    · obtain ⟨m, hm⟩ := h_ex_m ‖x‖ (mem_ball_zero_iff.1 hx)
      exact ((hm_derivs m).1 x (mem_ball_zero_iff.2 hm) t ht).2
    · obtain ⟨m, hm⟩ := h_ex_m ‖p.1‖ (mem_ball_zero_iff.1 hp.1)
      obtain ⟨v₁, _, _, hc₁, _, _, heq⟩ := (hm_derivs m).2.2.2.2
      have hmem : ball (0 : Euc N) (R_m m) ×ˢ univ ∈ 𝓝 p :=
        (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_zero_iff.2 hm, mem_univ p.2⟩
      rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hmem)]
      have hinter : (ball (0 : Euc N) (R_m m) ×ˢ univ) ∩ (ball 0 1 ×ˢ I₁) =
          ball 0 (R_m m) ×ˢ I₁ := by
        ext q
        exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩,
          fun h ↦ ⟨⟨h.1, mem_univ _⟩, ⟨ball_subset_ball (hR_m m).2.le h.1, h.2⟩⟩⟩
      rw [hinter]
      refine ((hc₁.mono (Set.prod_mono ball_subset_closedBall hI₁₃)) p
        ⟨mem_ball_zero_iff.2 hm, hp.2⟩).congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun q hq ↦ (heq q.1 hq.1 q.2 hq.2).1)
        (heq p.1 (mem_ball_zero_iff.2 hm) p.2 hp.2).1
    · obtain ⟨m, hm⟩ := h_ex_m ‖p.1‖ (mem_ball_zero_iff.1 hp.1)
      obtain ⟨_, v₂, _, _, hc₂, _, heq⟩ := (hm_derivs m).2.2.2.2
      have hmem : ball (0 : Euc N) (R_m m) ×ˢ univ ∈ 𝓝 p :=
        (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_zero_iff.2 hm, mem_univ p.2⟩
      rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hmem)]
      have hinter : (ball (0 : Euc N) (R_m m) ×ˢ univ) ∩ (ball 0 1 ×ˢ I₁) =
          ball 0 (R_m m) ×ˢ I₁ := by
        ext q
        exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩,
          fun h ↦ ⟨⟨h.1, mem_univ _⟩, ⟨ball_subset_ball (hR_m m).2.le h.1, h.2⟩⟩⟩
      rw [hinter]
      refine ((hc₂.mono (Set.prod_mono ball_subset_closedBall hI₁₃)) p
        ⟨mem_ball_zero_iff.2 hm, hp.2⟩).congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun q hq ↦ (heq q.1 hq.1 q.2 hq.2).2.1)
        (heq p.1 (mem_ball_zero_iff.2 hm) p.2 hp.2).2.1
    · obtain ⟨m, hm⟩ := h_ex_m ‖p.1‖ (mem_ball_zero_iff.1 hp.1)
      obtain ⟨_, _, v_t, _, _, hct, heq⟩ := (hm_derivs m).2.2.2.2
      have hmem : ball (0 : Euc N) (R_m m) ×ˢ univ ∈ 𝓝 p :=
        (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_zero_iff.2 hm, mem_univ p.2⟩
      rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hmem)]
      have hinter : (ball (0 : Euc N) (R_m m) ×ˢ univ) ∩ (ball 0 1 ×ˢ I₁) =
          ball 0 (R_m m) ×ˢ I₁ := by
        ext q
        exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩,
          fun h ↦ ⟨⟨h.1, mem_univ _⟩, ⟨ball_subset_ball (hR_m m).2.le h.1, h.2⟩⟩⟩
      rw [hinter]
      refine ((hct.mono (Set.prod_mono ball_subset_closedBall hI₁₃)) p
        ⟨mem_ball_zero_iff.2 hm, hp.2⟩).congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun q hq ↦ (heq q.1 hq.1 q.2 hq.2).2.2)
        (heq p.1 (mem_ball_zero_iff.2 hm) p.2 hp.2).2.2
  let f_inf (r s t : ℝ) : ℝ :=
    if r = 0 then deriv (u_inf 0) t - Δ (fun y ↦ u_inf y t) 0
    else limUnder atTop (fun j ↦ f r (max s 0) (t + t_seq (σ j) - 1))
  have hm_f_unif (m : ℕ) : ∃ g_m : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn g_m (Icc 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁)) ∧
      TendstoUniformlyOn (fun j (p : ℝ × ℝ × ℝ) ↦ f p.1 p.2.1 (p.2.2 + t_seq (σ j) - 1))
        g_m atTop (Ioo 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁)) := by
    obtain ⟨-, -, -, ⟨g_m, hgm_cont, hgm_unif⟩⟩ := hP_all m
    refine ⟨g_m, hgm_cont, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
    have h_clamp0 : Tendsto (fun j : ℕ ↦ H * (1 / ((σ j : ℝ) + 3)) ^ α) atTop (𝓝 0) := by
      have hinv : Tendsto (fun j : ℕ ↦ 1 / ((σ j : ℝ) + 3)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).comp
          hσ_sm.tendsto_atTop).congr fun j ↦ by dsimp; push_cast; ring
      simpa [Real.zero_rpow hα0.ne'] using
        (((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).tendsto 0).comp hinv).const_mul H
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hgm_unif) (ε / 2) (half_pos hε),
      h_clamp0.eventually (Iio_mem_nhds (half_pos hε))] with j hj1 hj2 p hp
    have hp_cl : p ∈ Icc 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁) := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    have h_err : dist (clampedF (σ j) p) (f p.1 p.2.1 (p.2.2 + t_seq (σ j) - 1)) < ε / 2 := by
      rw [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm]
      dsimp only [clampedF]
      have ⟨hp22_lo, hp22_hi⟩ := hp.2.2
      have ht_mem : p.2.2 + t_seq (σ j) - 1 ∈
          Icc (max 0 (t_seq (σ j) - ε₀)) (t_seq (σ j) + ε₀) :=
        ⟨max_le (by linarith [hp22_lo, hε₁_half, ht_ge1 _ (hσ_ge j)])
            (by linarith [hp22_lo, hε₁_le0]),
          by linarith [hp22_hi, hε₁_le0]⟩
      have hf2_b : |f p.1 p.2.1 (p.2.2 + t_seq (σ j) - 1) -
          f (clampUnit (σ j) p.1) p.2.1 (p.2.2 + t_seq (σ j) - 1)| ≤
          H * |p.1 - clampUnit (σ j) p.1| ^ α := by
        have h0 : |f p.1 p.2.1 (p.2.2 + t_seq (σ j) - 1) -
            f (clampUnit (σ j) p.1) p.2.1 (p.2.2 + t_seq (σ j) - 1)| ≤
            H * (|p.1 - clampUnit (σ j) p.1| ^ α +
              |(p.2.2 + t_seq (σ j) - 1) - (p.2.2 + t_seq (σ j) - 1)| ^ (α / 2)) := by
          rcases eq_or_lt_of_le hp.2.1.1 with hs0 | hs_pos
          · rw [← hs0]
            exact satisfiesF2With_at_zero hf1 hf2W (by linarith [ht_ge1 _ (hσ_ge j)])
              hp.1 (clampUnit_mem_Ioo _ p.1) ht_mem ht_mem
          · exact hf2_ineq (t_seq (σ j)) (by linarith [ht_ge1 _ (hσ_ge j)]) p.2.1 hs_pos
              p.1 hp.1 (clampUnit (σ j) p.1) (clampUnit_mem_Ioo _ p.1) _ ht_mem _ ht_mem
        simpa [sub_self, abs_zero, Real.zero_rpow (by positivity : α / 2 ≠ 0), add_zero] using h0
      have hr_err : |p.1 - clampUnit (σ j) p.1| ^ α ≤ (1 / ((σ j : ℝ) + 3)) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_sub_clampUnit_le (σ j) (Ioo_subset_Icc_self hp.1))
          hα0.le
      exact (hf2_b.trans (mul_le_mul_of_nonneg_left hr_err hH)).trans_lt hj2
    have h1 : dist (g_m p) (clampedF (σ j) p) < ε / 2 := hj1 p hp_cl
    linarith [dist_triangle (g_m p) (clampedF (σ j) p) (f p.1 p.2.1 (p.2.2 + t_seq (σ j) - 1))]
  have hf_eq_gm (m : ℕ) : ∃ g_m : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn g_m (Icc 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁)) ∧
      (∀ p ∈ Ioo 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁), f_inf p.1 p.2.1 p.2.2 = g_m p) ∧
      TendstoUniformlyOn (fun j (p : ℝ × ℝ × ℝ) ↦ f p.1 p.2.1 (p.2.2 + t_seq (σ j) - 1))
        (fun p ↦ f_inf p.1 p.2.1 p.2.2) atTop (Ioo 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁)) := by
    obtain ⟨g_m, hgm_cont, hgm_unif⟩ := hm_f_unif m
    have heq : ∀ p ∈ Ioo 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁), f_inf p.1 p.2.1 p.2.2 = g_m p := by
      intro p hp
      dsimp only [f_inf]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hp.1.1.ne', max_eq_left hp.2.1.1]
      exact (hgm_unif.tendsto_at hp).limUnder_eq
    refine ⟨g_m, hgm_cont, heq, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
    exact ((Metric.tendstoUniformlyOn_iff.1 hgm_unif) ε hε).mono fun j hj p hp ↦ by
      rw [heq p hp]; exact hj p hp
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt1⟩, σ, hσ_sm, u_inf, f_inf, hu_inf_c21,
    hu_inf_cont.mono (Set.prod_mono Subset.rfl hI₁₃), fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_, hu_unif_cl, fun R hR ↦ ?_, fun M' _hM' ↦ ?_,
    fun x hx t ht ↦ ?_, fun M' hM' ↦ ?_, ?_, fun r hr t ht s hs ↦ ?_⟩
  · have hlim : Tendsto (fun j ↦ u x (t + t_seq (σ j) - 1)) atTop (𝓝 (u_inf x t)) :=
      tendsto_at_pair hu_unif_cl x t ⟨sphere_subset_closedBall hx, ht⟩
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr fun j ↦ (hu_sol.zero_on_sphere hx
        (by linarith [ht.1, ht_ge1 _ (hσ_ge j), hε₁_half])).symm)
  · have hpt := tendsto_at_pair hu_unif_cl x t ⟨hx, ht⟩
    have ht_pos (j : ℕ) : 0 < t + t_seq (σ j) - 1 :=
      by linarith [ht.1, ht_ge1 _ (hσ_ge j), hε₁_half]
    have hnn : 0 ≤ u_inf x t := by
      by_cases hxb : x ∈ ball (0 : Euc N) 1
      · exact ge_of_tendsto hpt (Eventually.of_forall fun j ↦ (hu_pos x hxb _ (ht_pos j)).le)
      · have hxs : x ∈ sphere (0 : Euc N) 1 := by
          rw [mem_sphere_zero_iff_norm]; exact le_antisymm (mem_closedBall_zero_iff.1 hx)
            (not_lt.1 fun h ↦ hxb (mem_ball_zero_iff.2 h))
        exact ge_of_tendsto hpt (Eventually.of_forall fun j ↦
          (hu_sol.zero_on_sphere hxs (ht_pos j)).ge)
    have hbd : |u_inf x t| ≤ M := le_of_tendsto hpt.abs
      (Eventually.of_forall fun j ↦ hu_bdd x hx _ (ht_pos j).le)
    exact ⟨hnn, hbd⟩
  · obtain ⟨m, hm⟩ := h_ex_m R hR.2
    have hsub_R : closedBall (0 : Euc N) R ×ˢ I₁ ⊆ ball 0 (R_m m) ×ˢ I₁ :=
      Set.prod_mono (closedBall_subset_ball hm) Subset.rfl
    exact ⟨(hm_derivs m).2.1.mono hsub_R, (hm_derivs m).2.2.1.mono hsub_R,
      (hm_derivs m).2.2.2.1.mono hsub_R⟩
  · obtain ⟨m, hm⟩ := exists_nat_ge M'
    have hMm : M' ≤ M_m m := by dsimp [M_m]; linarith
    obtain ⟨_, _, _, hunif⟩ := hf_eq_gm m
    exact hunif.mono (Set.prod_mono Subset.rfl (Set.prod_mono
      (fun s hs ↦ ⟨hs.1.le, hs.2.trans hMm⟩) Subset.rfl))
  · by_cases hx0 : x = 0
    · subst hx0; simp only [norm_zero, f_inf, ↓reduceIte]
    · have hrx : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx⟩
      obtain ⟨m, hm⟩ := h_ex_m ‖x‖ hrx.2
      have hx_Rm : x ∈ ball (0 : Euc N) (R_m m) := mem_ball_zero_iff.2 hm
      have h_dt := tendsto_at_pair (hm_derivs m).2.2.2.1 x t ⟨hx_Rm, ht⟩
      have h_lap : Tendsto (fun j ↦ Δ (fun y ↦ u y (t + t_seq (σ j) - 1)) x) atTop
          (𝓝 (Δ (fun y ↦ u_inf y t) x)) := by
        have htr := (TauCeti.traceL (E := Euc N) (F := ℝ)).continuous.tendsto _ |>.comp
          (tendsto_at_pair (hm_derivs m).2.2.1 x t ⟨hx_Rm, ht⟩)
        rw [TauCeti.laplacian_eq_traceL]
        exact htr.congr fun j ↦
          (TauCeti.laplacian_eq_traceL (fun y ↦ u y (t + t_seq (σ j) - 1)) x).symm
      have h_lhs : Tendsto (fun j ↦ deriv (u x) (t + t_seq (σ j) - 1) -
          Δ (fun y ↦ u y (t + t_seq (σ j) - 1)) x) atTop
          (𝓝 (deriv (u_inf x) t - Δ (fun y ↦ u_inf y t) x)) := h_dt.sub h_lap
      obtain ⟨L_M, _hLM_nn, hLip_M⟩ := hf1 M hM
      have h_u_tend : Tendsto (fun j ↦ u x (t + t_seq (σ j) - 1)) atTop (𝓝 (u_inf x t)) :=
        tendsto_at_pair hu_unif_cl x t ⟨ball_subset_closedBall hx, ht⟩
      have hu_inf_nn : 0 ≤ u_inf x t :=
        ge_of_tendsto h_u_tend (Eventually.of_forall fun j ↦
          (hu_pos x hx _ (by linarith [ht.1, ht_ge1 _ (hσ_ge j), hε₁_half])).le)
      have hu_inf_bdd : |u_inf x t| ≤ M := le_of_tendsto h_u_tend.abs (Eventually.of_forall fun j ↦
        hu_bdd x (ball_subset_closedBall hx) _ (by linarith [ht.1, ht_ge1 _ (hσ_ge j), hε₁_half]))
      obtain ⟨mM, hmM⟩ := exists_nat_ge M
      have hMmM : M ≤ M_m mM := by dsimp [M_m]; linarith
      obtain ⟨_, _, _, hf_unifM⟩ := hf_eq_gm mM
      have h_fpt : Tendsto (fun j ↦ f ‖x‖ (u_inf x t) (t + t_seq (σ j) - 1)) atTop
          (𝓝 (f_inf ‖x‖ (u_inf x t) t)) :=
        tendsto_at_pair hf_unifM ‖x‖ (u_inf x t, t)
          ⟨hrx, ⟨hu_inf_nn, (le_abs_self _ |>.trans hu_inf_bdd).trans hMmM⟩, ht⟩
      have h_rhs_tend : Tendsto (fun j ↦ f ‖x‖ (u x (t + t_seq (σ j) - 1)) (t + t_seq (σ j) - 1))
          atTop (𝓝 (f_inf ‖x‖ (u_inf x t) t)) := by
        rw [Metric.tendsto_atTop] at h_u_tend h_fpt ⊢
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := h_u_tend (ε / (2 * (L_M + 1))) (by positivity)
        obtain ⟨N₂, hN₂⟩ := h_fpt (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
        have ht_pos_j : 0 < t + t_seq (σ j) - 1 := by linarith [ht.1, ht_ge1 _ (hσ_ge j), hε₁_half]
        have h1 : |u x (t + t_seq (σ j) - 1) - u_inf x t| < ε / (2 * (L_M + 1)) := by
          simpa [Real.dist_eq] using hN₁ j (le_trans (le_max_left _ _) hj)
        have h2 : |f ‖x‖ (u_inf x t) (t + t_seq (σ j) - 1) - f_inf ‖x‖ (u_inf x t) t| < ε / 2 := by
          simpa [Real.dist_eq] using hN₂ j (le_trans (le_max_right _ _) hj)
        have h3 := hLip_M ‖x‖ hrx (u x (t + t_seq (σ j) - 1))
          (abs_le.1 (hu_bdd x (ball_subset_closedBall hx) _ ht_pos_j.le))
          (u_inf x t) (abs_le.1 hu_inf_bdd) _ ht_pos_j.le
        have hL1 : L_M * |u x (t + t_seq (σ j) - 1) - u_inf x t| < ε / 2 := by
          have hle : L_M * |u x (t + t_seq (σ j) - 1) - u_inf x t| ≤
              (L_M + 1) * |u x (t + t_seq (σ j) - 1) - u_inf x t| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have hlt : (L_M + 1) * |u x (t + t_seq (σ j) - 1) - u_inf x t| < ε / 2 := by
            have := mul_lt_mul_of_pos_left h1 (by linarith : 0 < L_M + 1)
            rwa [show (L_M + 1) * (ε / (2 * (L_M + 1))) = ε / 2 by
              field_simp [show L_M + 1 ≠ 0 by linarith]] at this
          exact hle.trans_lt hlt
        rw [Real.dist_eq]
        exact (abs_sub_le _ (f ‖x‖ (u_inf x t) (t + t_seq (σ j) - 1)) _).trans_lt (by linarith)
      have h_lhs_eq : (fun j ↦ deriv (u x) (t + t_seq (σ j) - 1) -
          Δ (fun y ↦ u y (t + t_seq (σ j) - 1)) x) =
          (fun j ↦ f ‖x‖ (u x (t + t_seq (σ j) - 1)) (t + t_seq (σ j) - 1)) := funext fun j ↦
        hu_sol.pde_eq hx (by linarith [ht.1, ht_ge1 _ (hσ_ge j), hε₁_half])
      rw [h_lhs_eq] at h_lhs
      exact tendsto_nhds_unique h_lhs h_rhs_tend
  · obtain ⟨L', hL'_nn, hLip'⟩ := hf1 M' hM'
    obtain ⟨m, hm⟩ := exists_nat_ge M'
    have hMm : M' ≤ M_m m := by dsimp [M_m]; linarith
    obtain ⟨_, _, _, hunif⟩ := hf_eq_gm m
    refine ⟨L', hL'_nn, fun r hr s₁ hs₁ s₂ hs₂ t ht ↦ ?_⟩
    have hm1 : max s₁ 0 ∈ Icc 0 (M_m m) := ⟨le_max_right _ _, max_le (hs₁.2.trans hMm) (hM_m m).le⟩
    have hm2 : max s₂ 0 ∈ Icc 0 (M_m m) := ⟨le_max_right _ _, max_le (hs₂.2.trans hMm) (hM_m m).le⟩
    have h_t1 : Tendsto (fun j ↦ f r (max s₁ 0) (t + t_seq (σ j) - 1)) atTop
        (𝓝 (f_inf r s₁ t)) := by
      have h1 := tendsto_at_pair hunif r (max s₁ 0, t) ⟨hr, hm1, ht⟩
      dsimp only at h1
      rwa [show f_inf r (max s₁ 0) t = f_inf r s₁ t by
        dsimp only [f_inf]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hr.1.ne',
          ite_eq_right_iff.2 fun h ↦ absurd h hr.1.ne', max_eq_left (le_max_right s₁ 0)]] at h1
    have h_t2 : Tendsto (fun j ↦ f r (max s₂ 0) (t + t_seq (σ j) - 1)) atTop
        (𝓝 (f_inf r s₂ t)) := by
      have h2 := tendsto_at_pair hunif r (max s₂ 0, t) ⟨hr, hm2, ht⟩
      dsimp only at h2
      rwa [show f_inf r (max s₂ 0) t = f_inf r s₂ t by
        dsimp only [f_inf]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hr.1.ne',
          ite_eq_right_iff.2 fun h ↦ absurd h hr.1.ne', max_eq_left (le_max_right s₂ 0)]] at h2
    have h_abs : |max s₁ 0 - max s₂ 0| ≤ |s₁ - s₂| := abs_max_sub_max_le_abs s₁ s₂ 0
    exact (le_of_tendsto (h_t1.sub h_t2).abs (Eventually.of_forall fun j ↦
      hLip' r hr (max s₁ 0) ⟨by linarith [hm1.1, hM'], le_trans (max_le hs₁.2 hM'.le) le_rfl⟩
        (max s₂ 0) ⟨by linarith [hm2.1, hM'], le_trans (max_le hs₂.2 hM'.le) le_rfl⟩
        (t + t_seq (σ j) - 1) (by linarith [ht.1, ht_ge1 _ (hσ_ge j), hε₁_half]))).trans
      (mul_le_mul_of_nonneg_left h_abs hL'_nn)
  · intro p hp
    obtain ⟨m, hm⟩ := exists_nat_gt |p.2.1|
    have hm_lt : |p.2.1| < M_m m := by dsimp [M_m]; linarith
    obtain ⟨g_m, hgm_cont, hgm_eq, _⟩ := hf_eq_gm m
    have hmem : (univ : Set ℝ) ×ˢ (Ioo (-(M_m m)) (M_m m) ×ˢ univ) ∈ 𝓝 p :=
      (isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)).mem_nhds
        ⟨mem_univ _, abs_lt.1 hm_lt, mem_univ _⟩
    rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hmem)]
    set S_loc : Set (ℝ × ℝ × ℝ) :=
      ((univ : Set ℝ) ×ˢ (Ioo (-(M_m m)) (M_m m) ×ˢ univ)) ∩ (Ioo 0 1 ×ˢ (univ ×ˢ I₁))
    have hmap : MapsTo (fun q : ℝ × ℝ × ℝ ↦ (q.1, max q.2.1 0, q.2.2)) S_loc
        (Icc 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁)) := fun q hq ↦
      ⟨Ioo_subset_Icc_self hq.2.1,
        ⟨le_max_right _ _, max_le hq.1.2.1.2.le (hM_m m).le⟩, hq.2.2.2⟩
    have hc_map : Continuous (fun q : ℝ × ℝ × ℝ ↦ (q.1, max q.2.1 0, q.2.2)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd |>.max continuous_const).prodMk
        (continuous_snd.comp continuous_snd))
    have h_comp : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ ↦ g_m (q.1, max q.2.1 0, q.2.2))
        S_loc p :=
      ContinuousWithinAt.comp
        (f := fun q : ℝ × ℝ × ℝ ↦ (q.1, max q.2.1 0, q.2.2))
        (hgm_cont _ (hmap ⟨⟨mem_univ _, abs_lt.1 hm_lt, mem_univ _⟩, hp⟩))
        hc_map.continuousWithinAt hmap
    have heq_on : ∀ q ∈ S_loc, f_inf q.1 q.2.1 q.2.2 = g_m (q.1, max q.2.1 0, q.2.2) := by
      intro q hq
      have hq_mem : (q.1, max q.2.1 0, q.2.2) ∈ Ioo 0 1 ×ˢ (Icc 0 (M_m m) ×ˢ I₁) :=
        ⟨hq.2.1, ⟨le_max_right _ _, max_le hq.1.2.1.2.le (hM_m m).le⟩, hq.2.2.2⟩
      have heq0 := hgm_eq _ hq_mem
      have heq1 : f_inf q.1 q.2.1 q.2.2 = f_inf q.1 (max q.2.1 0) q.2.2 := by
        dsimp only [f_inf]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hq.2.1.1.ne',
          ite_eq_right_iff.2 fun h ↦ absurd h hq.2.1.1.ne', max_eq_left (le_max_right _ _)]
      exact heq1.trans heq0
    exact h_comp.congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono heq_on)
      (heq_on p ⟨⟨mem_univ _, abs_lt.1 hm_lt, mem_univ _⟩, hp⟩)
  · obtain ⟨m, hm⟩ := exists_nat_ge s
    have hMm : s ≤ M_m m := by dsimp [M_m]; linarith
    obtain ⟨_, _, _, hunif⟩ := hf_eq_gm m
    exact tendsto_at_pair hunif r (s, t) ⟨hr, ⟨hs, hMm⟩, ht⟩

/-- **ω-limit cylinder extraction theorem** (`main.tex` lines 467–562, `arXiv:2409.05366v1`):
for every `φ ∈ omegaLimitSet u`, there exists a shifted parabolic cylinder `(u_inf, f_inf)` on
`B_1(0) × [1 - ε₁, 1 + ε₁]` passing through `u_inf(·, 1) = φ`, taking values in `omegaLimitSet u`,
strictly positive and nondecreasing in `t` with `∂_t u_inf - Δ u_inf = f_inf(‖x‖, u_inf, t)`,
zero on `∂B_1(0)`, and preserving `(F1)` and `(F3)`. -/
theorem exists_limit_cylinder_of_mem_omegaLimitSet {N : ℕ} (hN : 1 ≤ N)
    {M B_x B_t : ℝ} (hM : 0 < M) (hBx : 0 ≤ B_x) (hBt : 0 ≤ B_t)
    {f : ℝ → ℝ → ℝ → ℝ} (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f) (hf3 : SatisfiesF3 N f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hut_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u) :
    ∃ ε₁ > 0, ∃ u_inf : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, ∃ f_inf : ℝ → ℝ → ℝ → ℝ,
      ε₁ < 1 ∧
      IsParabolicC21On (Metric.ball 0 1) (Set.Icc (1 - ε₁) (1 + ε₁)) u_inf ∧
      ContinuousOn (Function.uncurry u_inf)
        (Metric.closedBall 0 1 ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), u_inf x t = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, u_inf x 1 = φ x) ∧
      (∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), (fun x ↦ u_inf x t) ∈ omegaLimitSet u) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          0 < u_inf x t ∧ u_inf x t ≤ M ∧ 0 ≤ deriv (u_inf x) t) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          deriv (u_inf x) t - Δ (fun y ↦ u_inf y t) x = f_inf ‖x‖ (u_inf x t) t) ∧
      (∃ L_inf ≥ 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ s₁ ∈ Set.Icc (-M) M, ∀ s₂ ∈ Set.Icc (-M) M,
        ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          |f_inf r s₁ t - f_inf r s₂ t| ≤ L_inf * |s₁ - s₂|) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
        ContinuousOn (fun s ↦ f_inf r s t) (Set.Ioi 0)) ∧
      (∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), ∀ s > 0,
        ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, r₁ ≤ r₂ →
          (1 + r₂ ^ 2) ^ (((N : ℝ) + 2) / 2) *
            f_inf r₂ ((1 + r₂ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t ≤
          (1 + r₁ ^ 2) ^ (((N : ℝ) + 2) / 2) *
            f_inf r₁ ((1 + r₁ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t) := by
  obtain ⟨_, _, t_seq, ht_top, ht_unif⟩ := (mem_omegaLimitSet_iff u φ).1 hφ
  obtain ⟨ε₁, hε₁, σ, hσ, u_inf, f_inf, hu_reg, hu_cont, hu_bdry, hu_bds, hu_unif,
    hderiv_unif, _, hpde, hLip_ex, hf_cont, hf_pt⟩ :=
    exists_subseq_shifted_reactionDiffusion_limit hN hM hBx hBt hf1 hf2 hu_sol hu_pos hu_bdd
      hgrad hut_bdd t_seq ht_top
  let I₁ : Set ℝ := Set.Icc (1 - ε₁) (1 + ε₁)
  have h1_mem : (1 : ℝ) ∈ I₁ := ⟨by linarith [hε₁.1], by linarith [hε₁.1]⟩
  have hω_slice (t : ℝ) (ht : t ∈ I₁) : (fun x ↦ u_inf x t) ∈ omegaLimitSet u := by
    refine ⟨hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩,
      fun x hx ↦ hu_bdry x hx t ht, fun j ↦ t + t_seq (σ j) - 1, ?_, ?_⟩
    · have h1 := (ht_top.comp hσ.tendsto_atTop).atTop_add (tendsto_const_nhds (x := t - 1))
      exact h1.congr fun j ↦ by dsimp only [Pi.add_apply, Function.comp_apply]; ring
    · exact Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
        ((Metric.tendstoUniformlyOn_iff.1 hu_unif) ε hε).mono fun _ hj x hx ↦
          hj (x, t) ⟨hx, ht⟩
  have h_one (x : Euc N) (hx : x ∈ closedBall 0 1) : u_inf x 1 = φ x := by
    have h1_u : Tendsto (fun j ↦ u x (1 + t_seq (σ j) - 1)) atTop (𝓝 (u_inf x 1)) :=
      tendsto_at_pair hu_unif x 1 ⟨hx, h1_mem⟩
    have h1 : Tendsto (fun j ↦ u x (t_seq (σ j))) atTop (𝓝 (u_inf x 1)) :=
      h1_u.congr fun j ↦ congrArg (u x) (add_sub_cancel_left 1 (t_seq (σ j)))
    have h2 : Tendsto (fun j ↦ u x (t_seq (σ j))) atTop (𝓝 (φ x)) :=
      (ht_unif.tendsto_at hx).comp hσ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  obtain ⟨L_inf, hL_inf, hLip⟩ := hLip_ex M hM
  refine ⟨ε₁, hε₁.1, u_inf, f_inf, hε₁.2, hu_reg, hu_cont, hu_bdry, h_one, hω_slice,
    fun x hx t ht ↦ ?_, hpde, ⟨L_inf, hL_inf, hLip⟩, fun r hr t ht ↦ ?_,
    fun t ht s hs r₁ hr₁ r₂ hr₂ hr₁₂ ↦ ?_⟩
  · have hpos_x : 0 < u_inf x t :=
      pos_on_ball_of_mem_omegaLimitSet hu_sol hu_pos hut_nonneg (hω_slice t ht) x hx
    have hle_M : u_inf x t ≤ M :=
      le_trans (le_abs_self _) (hu_bds x (ball_subset_closedBall hx) t ht).2
    have hdt_nn : 0 ≤ deriv (u_inf x) t := by
      set R : ℝ := (1 + ‖x‖) / 2
      have hx_b : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [R]; linarith [norm_nonneg x],
        by dsimp [R]; linarith⟩
      have hx_R : x ∈ closedBall 0 R := mem_closedBall_zero_iff.2 (by dsimp [R]; linarith)
      have ht_unif_x := tendsto_at_pair (hderiv_unif R hR).2.2 x t ⟨hx_R, ht⟩
      have hev_pos : ∀ᶠ j in atTop, 0 < t + t_seq (σ j) - 1 :=
        ((ht_top.comp hσ.tendsto_atTop).eventually (Ici_mem_atTop 1)).mono fun j hj ↦ by
          linarith [ht.1, hε₁.2, show 1 ≤ t_seq (σ j) from hj]
      exact ge_of_tendsto ht_unif_x (hev_pos.mono fun j hj ↦ hut_nonneg x hx _ hj)
    exact ⟨hpos_x, hle_M, hdt_nn⟩
  · refine (hf_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun s _ ↦ ⟨hr, mem_univ _, ht⟩).mono Subset.rfl
  · obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
      ((ht_top.comp hσ.tendsto_atTop).eventually (Ici_mem_atTop 1))
    set s₁ : ℝ := (1 + r₁ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s
    set s₂ : ℝ := (1 + r₂ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s
    have hs₁_nn : 0 ≤ s₁ := by dsimp [s₁]; positivity
    have hs₂_nn : 0 ≤ s₂ := by dsimp [s₂]; positivity
    have htend1 := (hf_pt r₁ hr₁ t ht s₁ hs₁_nn).const_mul ((1 + r₁ ^ 2) ^ (((N : ℝ) + 2) / 2))
    have htend2 := (hf_pt r₂ hr₂ t ht s₂ hs₂_nn).const_mul ((1 + r₂ ^ 2) ^ (((N : ℝ) + 2) / 2))
    refine le_of_tendsto_of_tendsto htend2 htend1 (eventually_atTop.2 ⟨k₁, fun j hj ↦ ?_⟩)
    exact hf3 (t + t_seq (σ j) - 1) (by linarith [ht.1, hε₁.2, show 1 ≤ t_seq (σ j) from hk₁ j hj])
      s hs r₁ hr₁ r₂ hr₂ hr₁₂

end Papers.arxiv_2409_05366
end
