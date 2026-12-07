module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.MainTheorem
public import Papers.arxiv_2411_00979.UniformSubsetLift

import Mathlib.Probability.Independence.Integration

/-!
# Randomized Subset Averaging Core (`arXiv:2411.00979`)

Core deterministic and stochastic theory for the randomized multi-index subset averaging output
scheme (`main.tex:566`, `Algorithm 2` line 20 at `main.tex:966`): uniform empirical averaging
`remSubsetAvg`, finite two-stage history factorization (`histMidSub`, `padSeqSub`,
`remX_eq_histMidSub`, `int_histMidSub`), Case 1 expected gap bounds
(`integral_gmviGap_subsetAvg_le_remWeightedGap`, `integral_gmviGap_subsetAvg_le`), and the
abstract outer-`sup` Case 2 bound (`sSup_integral_gmviGap_subsetAvg_le`).

## Main declarations

- `remSubsetAvg`, `remSubsetAvg_apply`, `remSubsetAvg_eq_of_subset`,
  `mem_remSubsetAvg_of_convex`, `gmviGap_remSubsetAvg_le`: empirical subset average on
  `(Finset.Icc 1 K).filter (· ∈ S_K)`, convexity preservation, and deterministic gap bound.
- `integral_gmviGap_subsetAvg_le_remWeightedGap`, `integral_gmviGap_subsetAvg_le`: general-`γ`
  Case 1 convergence bound for any independent random subset `S` matching `(a i / remA a K)`
  marginal selection weights `subsetWeight`.
- `sSup_integral_gmviGap_subsetAvg_le`: outer-`sup` Case 2 (`γ = 0`) bound
  `sup_{x ∈ domG} E[gmviGap F g (remSubsetAvg ... (S ω) K) x]` with sharp constant `1` for any
  `IsDualNormPair pNorm qNorm`.

## Source correspondence (`arXiv:2411.00979v2`)

Read against `main.tex` (lines 558–566, 949, 965–967).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section DeterministicSubsetAvg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform empirical average of `xSeq i` over the active indices
`(Finset.Icc 1 K).filter (· ∈ S_K)` (`main.tex:566, 966`). -/
@[expose] noncomputable def remSubsetAvg (xSeq : ℕ → E) (S_K : Finset ℕ) (K : ℕ) : E :=
  (((Finset.Icc 1 K).filter (· ∈ S_K)).card : ℝ)⁻¹ •
    ∑ i ∈ (Finset.Icc 1 K).filter (· ∈ S_K), xSeq i

@[grind =]
theorem remSubsetAvg_apply (xSeq : ℕ → E) (S_K : Finset ℕ) (K : ℕ) :
    remSubsetAvg xSeq S_K K = (((Finset.Icc 1 K).filter (· ∈ S_K)).card : ℝ)⁻¹ •
      ∑ i ∈ (Finset.Icc 1 K).filter (· ∈ S_K), xSeq i := rfl

/-- When `S_K ⊆ Finset.Icc 1 K`, `remSubsetAvg` simplifies directly to
`(S_K.card : ℝ)⁻¹ • ∑ i ∈ S_K, xSeq i`. -/
theorem remSubsetAvg_eq_of_subset (xSeq : ℕ → E) {S_K : Finset ℕ} {K : ℕ}
    (hsub : S_K ⊆ Finset.Icc 1 K) :
    remSubsetAvg xSeq S_K K = (S_K.card : ℝ)⁻¹ • ∑ i ∈ S_K, xSeq i := by
  have hf : (Finset.Icc 1 K).filter (· ∈ S_K) = S_K := by
    ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  rw [remSubsetAvg_apply, hf]

/-- Convexity preservation: if `domG` is convex, the active subset is nonempty, and every selected
iterate `xSeq i` lies in `domG`, then `remSubsetAvg xSeq S_K K ∈ domG`. -/
theorem mem_remSubsetAvg_of_convex {domG : Set E} (hconv : Convex ℝ domG) {xSeq : ℕ → E}
    {S_K : Finset ℕ} {K : ℕ} (hne : ((Finset.Icc 1 K).filter (· ∈ S_K)).Nonempty)
    (hx : ∀ i ∈ (Finset.Icc 1 K).filter (· ∈ S_K), xSeq i ∈ domG) :
    remSubsetAvg xSeq S_K K ∈ domG := by
  let s := (Finset.Icc 1 K).filter (· ∈ S_K)
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hne)
  rw [remSubsetAvg_apply, Finset.smul_sum]
  refine hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hpos.le) ?_ hx
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- Deterministic convexity inequality (`main.tex:566`): when `g` is convex on `domG` and the
selected iterates lie in `domG`,
`gmviGap F g (remSubsetAvg xSeq S_K K) x` is bounded above by the average of
`gmviGap F g (xSeq i) x` over `i ∈ (Finset.Icc 1 K).filter (· ∈ S_K)`. -/
theorem gmviGap_remSubsetAvg_le {domG : Set E} {F : E → E} {g : E → ℝ}
    (hg_conv : ConvexOn ℝ domG g) {xSeq : ℕ → E} {S_K : Finset ℕ} {K : ℕ}
    (hne : ((Finset.Icc 1 K).filter (· ∈ S_K)).Nonempty)
    (hx : ∀ i ∈ (Finset.Icc 1 K).filter (· ∈ S_K), xSeq i ∈ domG) (x : E) :
    gmviGap F g (remSubsetAvg xSeq S_K K) x ≤
      (((Finset.Icc 1 K).filter (· ∈ S_K)).card : ℝ)⁻¹ *
        ∑ i ∈ (Finset.Icc 1 K).filter (· ∈ S_K), gmviGap F g (xSeq i) x := by
  let s := (Finset.Icc 1 K).filter (· ∈ S_K)
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hne)
  let w : ℕ → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr hpos.le
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have havg_eq : remSubsetAvg xSeq S_K K = ∑ i ∈ s, w i • xSeq i := by
    rw [remSubsetAvg_apply, Finset.smul_sum]
  have hg_le : g (remSubsetAvg xSeq S_K K) ≤ ∑ i ∈ s, w i * g (xSeq i) := by
    simpa only [havg_eq, smul_eq_mul] using hg_conv.map_sum_le hw_nn hw_sum hx
  have hinner : ⟪F x, remSubsetAvg xSeq S_K K - x⟫_ℝ =
      ∑ i ∈ s, w i * ⟪F x, xSeq i - x⟫_ℝ := by
    have hsub : remSubsetAvg xSeq S_K K - x = ∑ i ∈ s, w i • (xSeq i - x) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, havg_eq]
    rw [hsub, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right ..
  have hgx : g x = ∑ i ∈ s, w i * g x := by rw [← Finset.sum_mul, hw_sum, one_mul]
  rw [gmviGap_apply, hinner, hgx, Finset.mul_sum]
  simp only [gmviGap_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

end DeterministicSubsetAvg

section StochasticSubsetAvg

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma filter_Icc_measurable {S : Ω → Finset ℕ} (hS_m : Measurable S) (K : ℕ) :
    Measurable (fun ω ↦ (Finset.Icc 1 K).filter (· ∈ S ω)) :=
  (Measurable.of_discrete : Measurable (fun s : Finset ℕ ↦ (Finset.Icc 1 K).filter (· ∈ s))).comp
    hS_m

section PrefixFactor

/-- Finite two-stage index-history projection `(J_0, ..., J_k; J'_0, ..., J'_{k-1})` up to
step `k`. -/
@[expose] noncomputable def histMidSub {m : ℕ} [NeZero m] (k : ℕ)
    (J J' : ℕ → Ω → Fin m) (ω : Ω) :
    (Fin (k + 1) → Fin m) × (Fin (k + 1) → Fin m) :=
  (fun i ↦ J i.1 ω, fun i ↦ if i.1 < k then J' i.1 ω else 0)

/-- Zero-padded extension of a finite index vector `v : Fin (k + 1) → Fin m` to `ℕ → Fin m`. -/
@[expose] def padSeqSub {m : ℕ} [NeZero m] (k : ℕ) (v : Fin (k + 1) → Fin m) (i : ℕ) : Fin m :=
  if h : i < k + 1 then v ⟨i, h⟩ else 0

private lemma remDet_prefix_agree_sub {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) :
    ∀ k : ℕ, ∀ {jSeq₁ j'Seq₁ jSeq₂ j'Seq₂ : ℕ → Fin m},
      (∀ i, 1 ≤ i → i ≤ k → jSeq₁ i = jSeq₂ i) →
      (∀ i, 1 ≤ i → i < k → j'Seq₁ i = j'Seq₂ i) →
      (remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ k =
          remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ k ∧
        remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ k =
          remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ k ∧
        remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ k =
          remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ k) ∧
      ((∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (k - 1) j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (k - 1) j) ∧
        (∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (k - 2) j =
          remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (k - 2) j))
  | 0, _, _, _, _, _, _ => by
    refine ⟨⟨by simp [remXDet_zero], by simp [remZDet_zero], by simp [remFhatDet_zero]⟩,
      ⟨fun _ ↦ by simp [remFtildeEntryDet_zero], fun _ ↦ by simp [remFtildeEntryDet_zero]⟩⟩
  | n + 1, jSeq₁, j'Seq₁, jSeq₂, j'Seq₂, hj, hj' => by
    have ih := remDet_prefix_agree_sub domG Fcomp g ψ x₀ p a n
      (fun i h1 h2 ↦ hj i h1 (by omega)) (fun i h1 h2 ↦ hj' i h1 (by omega))
    have hft_prev : ∀ j, remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n j =
        remFtildeEntryDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n j := fun j ↦ by
      cases n with
      | zero => simp [remFtildeEntryDet_zero]
      | succ r =>
        rw [remFtildeEntryDet_succ, remFtildeEntryDet_succ]
        simp only [hj' (r + 1) (by omega) (by omega)]
        split_ifs
        · exact congrArg _ ih.1.1
        · simpa using ih.2.1 j
    have hft : remFtildeDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ n =
        remFtildeDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ n := by
      simp only [remFtildeDet_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hft_prev j
    have hfhat : remFhatDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
        remFhatDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
      simp only [remFhatDet_succ, hft, hj (n + 1) (by omega) le_rfl, ih.1.1, ih.2.1]
    have hz : remZDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
        remZDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
      simp only [remZDet_succ, ih.1.2.1, hfhat]
    have hx : remXDet domG Fcomp g ψ x₀ p a jSeq₁ j'Seq₁ (n + 1) =
        remXDet domG Fcomp g ψ x₀ p a jSeq₂ j'Seq₂ (n + 1) := by
      simp only [remXDet_succ, hz]
    exact ⟨⟨hx, hz, hfhat⟩, ⟨hft_prev, fun j ↦ by simpa using ih.2.1 j⟩⟩

omit mΩ in
/-- Expresses the stochastic iterate `remX ... i ω` (`i ≤ K`) via the padded finite prefix
`histMidSub K J J' ω`. -/
lemma remX_eq_histMidSub {m : ℕ} [NeZero m] (domG : Set E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (p : Fin m → ℝ) (a : ℕ → ℝ) (J J' : ℕ → Ω → Fin m)
    {i K : ℕ} (hik : i ≤ K) (ω : Ω) :
    remX domG Fcomp g ψ x₀ p a J J' i ω = remXDet domG Fcomp g ψ x₀ p a
      (padSeqSub K (histMidSub K J J' ω).1) (padSeqSub K (histMidSub K J J' ω).2) i := by
  rw [remX_apply]
  exact ((remDet_prefix_agree_sub domG Fcomp g ψ x₀ p a i
    (fun t _ hti ↦ by simp [padSeqSub, histMidSub, show t < K + 1 by omega])
    (fun t _ hti ↦ by simp [padSeqSub, histMidSub, show t < K + 1 by omega,
      show t < K by omega])).1).1

private lemma measurable_histMidSub {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J') (K : ℕ) :
    Measurable[ℱp K] (histMidSub K J J') := by
  refine Measurable.prodMk
    ((@measurable_pi_iff _ _ _ (ℱp K) _ _).mpr fun i ↦ ?_)
    ((@measurable_pi_iff _ _ _ (ℱp K) _ _).mpr fun i ↦ ?_)
  · exact (hs.measurable_J i.1).mono (ℱp.mono (Nat.le_of_lt_succ i.2)) le_rfl
  · split_ifs with hik
    · exact ((hs.measurable_J' i.1).mono (ℱ.mono hik) le_rfl).mono (hs.le_plus K) le_rfl
    · exact measurable_const

private lemma sm_histMidSub {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J') (K : ℕ)
    {G : Type*} [NormedAddCommGroup G] {f : Ω → G}
    (φ : (Fin (K + 1) → Fin m) × (Fin (K + 1) → Fin m) → G)
    (hf : ∀ ω, f ω = φ (histMidSub K J J' ω)) :
    StronglyMeasurable[ℱp K] f := by
  rw [show f = φ ∘ histMidSub K J J' from funext hf]
  exact stronglyMeasurable_of_comp_finite (ℱp K) (measurable_histMidSub hs K) φ

/-- Any function factoring through the finite history `histMidSub K J J'` is Bochner integrable
under `IsRemSampling`. -/
lemma int_histMidSub {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J') (K : ℕ)
    {G : Type*} [NormedAddCommGroup G] {f : Ω → G}
    (φ : (Fin (K + 1) → Fin m) × (Fin (K + 1) → Fin m) → G)
    (hf : ∀ ω, f ω = φ (histMidSub K J J' ω)) :
    Integrable f μ := by
  have := hs.isProbabilityMeasure
  rw [show f = φ ∘ histMidSub K J J' from funext hf]
  exact (memLp_of_comp_finite ((measurable_histMidSub hs K).mono (ℱp.le K) le_rfl) φ
    1).integrable le_rfl

end PrefixFactor

private lemma integrable_gmviGap_subsetAvg {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') (domG : Set E) (F : E → E) (Fcomp : Fin m → E → E)
    (g ψ : E → ℝ) (x₀ : E) (a : ℕ → ℝ) (K : ℕ) (x : E) {S : Ω → Finset ℕ}
    (hS_m : Measurable S) :
    Integrable (fun ω ↦ gmviGap F g (remSubsetAvg
      (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) (S ω) K) x) μ := by
  have := hs.isProbabilityMeasure
  let h : Ω → ((Fin (K + 1) → Fin m) × (Fin (K + 1) → Fin m)) ×
      ↥((Finset.Icc 1 K).powerset) := fun ω ↦
    (histMidSub K J J' ω, ⟨(Finset.Icc 1 K).filter (· ∈ S ω),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩)
  have hh_m : Measurable h := ((measurable_histMidSub hs K).mono (ℱp.le K) le_rfl).prodMk
    ((filter_Icc_measurable hS_m K).subtype_mk)
  let Φ : ((Fin (K + 1) → Fin m) × (Fin (K + 1) → Fin m)) ×
      ↥((Finset.Icc 1 K).powerset) → ℝ := fun u ↦
    gmviGap F g (remSubsetAvg (fun i ↦ remXDet domG Fcomp g ψ x₀ p a
      (padSeqSub K u.1.1) (padSeqSub K u.1.2) i) u.2.1 K) x
  have hcomp : (fun ω ↦ gmviGap F g (remSubsetAvg
      (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) (S ω) K) x) = Φ ∘ h := by
    ext ω; dsimp only [Function.comp_apply, Φ, h]
    congr 1; rw [remSubsetAvg_apply, remSubsetAvg_apply]
    have hff : (Finset.Icc 1 K).filter (· ∈ (Finset.Icc 1 K).filter (· ∈ S ω)) =
        (Finset.Icc 1 K).filter (· ∈ S ω) := by
      ext i; simp only [Finset.mem_filter]; tauto
    rw [hff]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact remX_eq_histMidSub domG Fcomp g ψ x₀ p a J J' (Finset.mem_Icc.mp
      (Finset.mem_filter.mp hi).1).2 ω
  rw [hcomp]
  exact (memLp_of_comp_finite hh_m Φ 1).integrable le_rfl

/-- **Independent subset averaging vs. weighted gap inequality** (`main.tex:561, 566`): when `S` is
independent of `ℱp K` with `∀ᵐ ω, S ω ⊆ Finset.Icc 1 K`, `∀ᵐ ω, (S ω).Nonempty`, and marginal
weights `∫ ω, subsetWeight S i ω ∂μ = a i / remA a K`,
`E[gmviGap F g (remSubsetAvg (remX ... · ω) (S ω) K) x] ≤ E[remWeightedGap ... x]`. -/
theorem integral_gmviGap_subsetAvg_le_remWeightedGap {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ}
    {m : ℕ} [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m}
    (hs : IsRemSampling μ ℱ ℱp p q J J') {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E}
    {g ψ : E → ℝ} (hg_conv : ConvexOn ℝ domG g) {x₀ : E} (hx₀ : x₀ ∈ domG)
    {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r) {K : ℕ} (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG,
      IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (x : E) {S : Ω → Finset ℕ} (hS_m : Measurable S)
    (hS_indep : Indep (MeasurableSpace.comap S inferInstance) (ℱp K) μ)
    (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ Finset.Icc 1 K) (hS_ne : ∀ᵐ ω ∂μ, (S ω).Nonempty)
    (hS_law : ∀ i ∈ Finset.Icc 1 K, ∫ ω, subsetWeight S i ω ∂μ = a i / remA a K) :
    ∫ ω, gmviGap F g (remSubsetAvg (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) (S ω) K) x ∂μ ≤
      ∫ ω, remWeightedGap F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K x ∂μ := by
  have := hs.isProbabilityMeasure
  let G : ℕ → Ω → ℝ := fun i ω ↦ gmviGap F g (remX domG Fcomp g ψ x₀ p a J J' i ω) x
  have hG_sm : ∀ i ∈ Finset.Icc 1 K, StronglyMeasurable[ℱp K] (G i) := fun i hi ↦
    sm_histMidSub hs K (fun u ↦ gmviGap F g (remXDet domG Fcomp g ψ x₀ p a
      (padSeqSub K u.1) (padSeqSub K u.2) i) x) fun ω ↦ by
      dsimp only [G]; rw [remX_eq_histMidSub domG Fcomp g ψ x₀ p a J J'
        (Finset.mem_Icc.mp hi).2 ω]
  have hG_int : ∀ i ∈ Finset.Icc 1 K, Integrable (G i) μ := fun i hi ↦
    int_histMidSub hs K (fun u ↦ gmviGap F g (remXDet domG Fcomp g ψ x₀ p a
      (padSeqSub K u.1) (padSeqSub K u.2) i) x) fun ω ↦ by
      dsimp only [G]; rw [remX_eq_histMidSub domG Fcomp g ψ x₀ p a J J'
        (Finset.mem_Icc.mp hi).2 ω]
  have hw_m : ∀ i, Measurable (subsetWeight S i) := fun i ↦
    (subsetWeight_measurable S i).mono hS_m.comap_le le_rfl
  have hprod_int : ∀ i ∈ Finset.Icc 1 K, Integrable (fun ω ↦ subsetWeight S i ω * G i ω) μ :=
    fun i hi ↦ (hG_int i hi).bdd_mul (hw_m i).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (subsetWeight_nonneg S i ω)]; exact subsetWeight_le_one S i ω)
  have hpw : ∀ᵐ ω ∂μ, gmviGap F g (remSubsetAvg
        (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) (S ω) K) x ≤
      ∑ i ∈ Finset.Icc 1 K, subsetWeight S i ω * G i ω := by
    filter_upwards [hS_sub, hS_ne] with ω hsub hne
    have hf : (Finset.Icc 1 K).filter (· ∈ S ω) = S ω := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    have hne' : ((Finset.Icc 1 K).filter (· ∈ S ω)).Nonempty := hf.symm ▸ hne
    have hle := gmviGap_remSubsetAvg_le (F := F) hg_conv hne'
      (fun i _ ↦ remX_mem_domG Fcomp hx₀ p ha_nn hex J J' i ω) x
    rw [hf, Finset.mul_sum] at hle
    refine hle.trans_eq ?_
    rw [← Finset.sum_subset hsub fun i _ hi ↦ by
      simp only [subsetWeight_apply, hi, ↓reduceIte, zero_mul]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [subsetWeight_apply, hi, ↓reduceIte, G]
  have hlhs_int := integrable_gmviGap_subsetAvg hs domG F Fcomp g ψ x₀ a K x hS_m
  have hrhs_int := integrable_finsetSum (Finset.Icc 1 K) hprod_int
  have hmono := integral_mono_ae hlhs_int hrhs_int hpw
  rw [integral_finsetSum (Finset.Icc 1 K) hprod_int] at hmono
  have hdec : ∑ i ∈ Finset.Icc 1 K, ∫ ω, subsetWeight S i ω * G i ω ∂μ =
      ∑ i ∈ Finset.Icc 1 K, (a i / remA a K) * ∫ ω, G i ω ∂μ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hindep_fun : (subsetWeight S i) ⟂ᵢ[μ] (G i) := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right
        (indep_of_indep_of_le_left hS_indep (subsetWeight_measurable S i).comap_le)
        (hG_sm i hi).measurable.comap_le
    rw [hindep_fun.integral_fun_mul_eq_mul_integral (hw_m i).aestronglyMeasurable
      ((hG_sm i hi).mono (ℱp.le K)).aestronglyMeasurable, hS_law i hi]
  have hwg_eq : ∑ i ∈ Finset.Icc 1 K, (a i / remA a K) * ∫ ω, G i ω ∂μ =
      ∫ ω, remWeightedGap F g a (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) K x ∂μ := by
    have hcomm : ∑ i ∈ Finset.Icc 1 K, (a i / remA a K) * ∫ ω, G i ω ∂μ =
        ∫ ω, ∑ i ∈ Finset.Icc 1 K, (a i / remA a K) * G i ω ∂μ := by
      rw [integral_finsetSum (Finset.Icc 1 K) fun i hi ↦ (hG_int i hi).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
    rw [hcomm]; congr 1; ext ω
    rw [remWeightedGap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [G]; ring
  exact hmono.trans_eq (hdec.trans hwg_eq)

/-- **Theorem 1 Case 1 for Randomized Subset Averaging** (`main.tex:566`): for any `γ ≥ 0`,
`E[gmviGap F g (remSubsetAvg (remX ... · ω) (S ω) K) x] ≤ (D_ψ(x, x₀) - ...) / A_K`. -/
theorem integral_gmviGap_subsetAvg_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ} [NeZero m]
    {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) {pNorm qNorm g ψ : E → ℝ} {γ Lval : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hγ : 0 ≤ γ)
    (hg_sc : TauCeti.IsStronglyConvexWrt domG pNorm γ g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hdiff_x₀ : DifferentiableAt ℝ ψ x₀) (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {K : ℕ} (hK : 1 ≤ K) (ha_pos : ∀ i ∈ Finset.Icc 1 K, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ K →
      a i ^ 2 / (remA a i * γ + 1) ≤ (1 + q j / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)))
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 K,
      25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤ (remA a (i - 1) * γ + 1) / 4)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    {x : E} (hx : x ∈ domG) {S : Ω → Finset ℕ} (hS_m : Measurable S)
    (hS_indep : Indep (MeasurableSpace.comap S inferInstance) (ℱp K) μ)
    (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ Finset.Icc 1 K) (hS_ne : ∀ᵐ ω ∂μ, (S ω).Nonempty)
    (hS_law : ∀ i ∈ Finset.Icc 1 K, ∫ ω, subsetWeight S i ω ∂μ = a i / remA a K) :
    ∫ ω, gmviGap F g (remSubsetAvg (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) (S ω) K) x ∂μ ≤
      (bregmanDivergence ψ x x₀ - ((remA a K * γ + 1) / 4) *
        ∫ ω, pNorm (x - remX domG Fcomp g ψ x₀ p a J J' K ω) ^ 2 ∂μ) / remA a K :=
  (integral_gmviGap_subsetAvg_le_remWeightedGap hs (hg_sc.convexOn hγ) hx₀ ha_nn hex x hS_m
    hS_indep hS_sub hS_ne hS_law).trans
    (integral_remWeightedGap_le hs hsum hmono hd hγ hg_sc hψ_sc hx₀ hdiff_x₀ hp_pos hq_pos hlpq
      ha0 ha_nn hK ha_pos hstep_growth hstep_Lpq hex hx)

/-- **Case 2 Outer-`sup` Bound for Randomized Subset Averaging** (`main.tex:540–543, 566`):
under `25 * Lval ^ 2 * a_i ^ 2 ≤ 1 / 4` (hence both `75 / 2` and `45`),
`sup_{x ∈ domG} E[gmviGap F g (remSubsetAvg ... (S ω) K) x] ≤ sup_{y ∈ domG} D_ψ(y, x₀) / A_K`
whenever `D_ψ(·, x₀)` is bounded above on `domG`. -/
theorem sSup_integral_gmviGap_subsetAvg_le {μ : Measure Ω} {ℱ ℱp : Filtration ℕ mΩ} {m : ℕ}
    [NeZero m] {p q : Fin m → ℝ} {J J' : ℕ → Ω → Fin m} (hs : IsRemSampling μ ℱ ℱp p q J J')
    {domG : Set E} {F : E → E} {Fcomp : Fin m → E → E} (hsum : IsFiniteSumDecomp domG F Fcomp)
    (hmono : GameTheory.IsMonotoneOperatorOn domG F) {pNorm qNorm g ψ : E → ℝ} {Lval : ℝ}
    (hd : TauCeti.IsDualNormPair pNorm qNorm) (hg_conv : ConvexOn ℝ domG g)
    (hψ_sc : TauCeti.IsStronglyConvexWrt domG pNorm 1 ψ) {x₀ : E} (hx₀ : x₀ ∈ domG)
    (hdiff_x₀ : DifferentiableAt ℝ ψ x₀) (hp_pos : ∀ j, 0 < p j) (hq_pos : ∀ j, 0 < q j)
    (hlpq : IsLpqBound domG pNorm qNorm Fcomp p q Lval) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ r, 0 ≤ a r) {K : ℕ} (hK : 1 ≤ K) (ha_pos : ∀ i ∈ Finset.Icc 1 K, 0 < a i)
    (hstep_growth : ∀ j : Fin m, ∀ i, 2 ≤ i → i ≤ K → a i ^ 2 ≤ (1 + q j / 5) * a (i - 1) ^ 2)
    (hstep_Lpq : ∀ i ∈ Finset.Icc 1 K, (25 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (hD_bdd : BddAbove ((fun y ↦ bregmanDivergence ψ y x₀) '' domG))
    {S : Ω → Finset ℕ} (hS_m : Measurable S)
    (hS_indep : Indep (MeasurableSpace.comap S inferInstance) (ℱp K) μ)
    (hS_sub : ∀ᵐ ω ∂μ, S ω ⊆ Finset.Icc 1 K) (hS_ne : ∀ᵐ ω ∂μ, (S ω).Nonempty)
    (hS_law : ∀ i ∈ Finset.Icc 1 K, ∫ ω, subsetWeight S i ω ∂μ = a i / remA a K) :
    sSup ((fun x ↦ ∫ ω, gmviGap F g (remSubsetAvg
        (fun i ↦ remX domG Fcomp g ψ x₀ p a J J' i ω) (S ω) K) x ∂μ) '' domG) ≤
      sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) / remA a K := by
  have hAK := remA_pos_of_Icc ha_nn hK ha_pos
  refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hcase1 := integral_gmviGap_subsetAvg_le hs hsum hmono hd le_rfl
    (TauCeti.isStronglyConvexWrt_zero_iff.mpr hg_conv) hψ_sc hx₀ hdiff_x₀ hp_pos hq_pos hlpq ha0
    ha_nn hK ha_pos (by simpa only [mul_zero, zero_add, div_one] using hstep_growth)
    (fun i hi ↦ by simpa only [mul_zero, zero_add, div_one] using by linarith [hstep_Lpq i hi])
    hex hx hS_m hS_indep hS_sub hS_ne hS_law
  have hnn : 0 ≤ ((remA a K * 0 + 1) / 4) *
      ∫ ω, pNorm (x - remX domG Fcomp g ψ x₀ p a J J' K ω) ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hD_le : bregmanDivergence ψ x x₀ ≤ sSup ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) :=
    le_csSup hD_bdd ⟨x, hx, rfl⟩
  exact hcase1.trans ((div_le_div_of_nonneg_right (by linarith) hAK.le).trans
    (div_le_div_of_nonneg_right hD_le hAK.le))

/-- Upper boundedness of `bregmanDivergence ψ · x₀` on a compact set on which `ψ` is
continuous. -/
lemma bddAbove_bregman_of_isCompact {domG : Set E} {ψ : E → ℝ} (hcomp : IsCompact domG)
    (hψ_cont : ContinuousOn ψ domG) (x₀ : E) :
    BddAbove ((fun y ↦ bregmanDivergence ψ y x₀) '' domG) :=
  (((hψ_cont.sub continuousOn_const).sub (((fderiv ℝ ψ x₀).continuous.comp (continuous_id.sub
    continuous_const)).continuousOn)).congr fun y _ ↦ bregmanDivergence_def ψ y
    x₀).upperSemicontinuousOn.bddAbove_of_isCompact hcomp

end StochasticSubsetAvg

end Papers.arxiv_2411_00979
