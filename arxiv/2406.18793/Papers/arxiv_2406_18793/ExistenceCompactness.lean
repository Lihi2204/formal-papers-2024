module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.ExistenceInterp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences

/-!
# Joint Arzelà–Ascoli Extraction and Uniform Limit Calculus (`arXiv:2406.18793`)

Joint Arzelà–Ascoli subsequence extraction on `[0, 1] × [0, S]`, uniform-limit differentiation
passage, subsequence step-decay estimates, and integral/boundary/initial-value limit passage for
the piecewise-linear Rothe interpolants, verified under standard Lean axioms.

## Main declarations

* `extract_subseq_four`: joint subsequence extraction via `BoundedContinuousFunction.arzela_ascoli`
  for four uniformly bounded and equicontinuous sequences on `[0, 1] × [0, S]`.
* `integral_eq_sub_of_unif_tendsto_deriv`: uniform-convergence limit of `∫ Gₙ = Fₙ(b) - Fₙ(a)`.
* `exists_subseq_inv_sqrt_lt`: `O(1/N + 1/√N)` decay along a strictly increasing subsequence.
* `rothe_limit_int_bc`: passage of spatial/temporal integral relations, boundary conditions, and
  initial datum to the uniform limit tuple `(w₀, w₁, w₂, w₃, w_t)`.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section CompactnessAndLimits

private lemma bcf_subseq_of_equicont {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {F : ℕ → BoundedContinuousFunction K ℂ} {R : ℝ} (hbd : ∀ n x, ‖F n x‖ ≤ R)
    (heq : Equicontinuous (fun n (x : K) ↦ F n x)) :
    ∃ (G : BoundedContinuousFunction K ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 G) := by
  have hH : Equicontinuous ((↑) : Set.range F → K → ℂ) := by
    let idx : Set.range F → ℕ := fun f ↦ Classical.choose f.2
    have hidx : (fun (f : Set.range F) (x : K) ↦ (f : BoundedContinuousFunction K ℂ) x) =
        fun f x ↦ F (idx f) x := by
      ext f x; exact congrFun (congrArg DFunLike.coe (Classical.choose_spec f.2).symm) x
    rw [hidx]; exact heq.comp idx
  have hcp := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) R)
    (isCompact_closedBall 0 R) (Set.range F)
    (fun f x hf ↦ by rcases hf with ⟨n, rfl⟩; exact mem_closedBall_zero_iff.2 (hbd n x)) hH
  obtain ⟨G, _, φ, hφ, hlim⟩ := hcp.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  exact ⟨G, φ, hφ, hlim⟩

private lemma unif_of_bcf_tendsto {S : ℝ}
    {F : ℕ → BoundedContinuousFunction ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 S) ℂ}
    {G : BoundedContinuousFunction ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 S) ℂ} {φ : ℕ → ℕ}
    (ht : Tendsto (F ∘ φ) atTop (𝓝 G)) {f : ℕ → ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℂ}
    (hf : ∀ n x (hx : x ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc 0 S),
      F n ⟨(x, s), ⟨hx, hs⟩⟩ = f n x s)
    (hg : ∀ x (hx : x ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc 0 S),
      G ⟨(x, s), ⟨hx, hs⟩⟩ = g x s) :
    ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 S,
      ‖f (φ m) x s - g x s‖ < ε := fun ε hε ↦ by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ht ε hε
  refine ⟨M, fun m hm x hx s hs ↦ ?_⟩
  let p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 S) := ⟨(x, s), ⟨hx, hs⟩⟩
  rw [← hf (φ m) x hx s hs, ← hg x hx s hs, ← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := F (φ m)) (g := G) p).trans_lt (hM m hm)

theorem extract_subseq_four {S R₀ R₁ R₂ R₃ M₀ M₁ M₂ M₃ : ℝ} (hS : 0 < S)
    {f₀ f₁ f₂ f₃ : ℕ → ℝ → ℝ → ℂ}
    (hc₀ : ∀ n, ContinuousOn (Function.uncurry (f₀ n)) (Icc 0 1 ×ˢ Icc 0 S))
    (hc₁ : ∀ n, ContinuousOn (Function.uncurry (f₁ n)) (Icc 0 1 ×ˢ Icc 0 S))
    (hc₂ : ∀ n, ContinuousOn (Function.uncurry (f₂ n)) (Icc 0 1 ×ˢ Icc 0 S))
    (hc₃ : ∀ n, ContinuousOn (Function.uncurry (f₃ n)) (Icc 0 1 ×ˢ Icc 0 S))
    (hb₀ : ∀ n x s, x ∈ Icc 0 1 → s ∈ Icc 0 S → ‖f₀ n x s‖ ≤ R₀)
    (hb₁ : ∀ n x s, x ∈ Icc 0 1 → s ∈ Icc 0 S → ‖f₁ n x s‖ ≤ R₁)
    (hb₂ : ∀ n x s, x ∈ Icc 0 1 → s ∈ Icc 0 S → ‖f₂ n x s‖ ≤ R₂)
    (hb₃ : ∀ n x s, x ∈ Icc 0 1 → s ∈ Icc 0 S → ‖f₃ n x s‖ ≤ R₃)
    (hm₀ : ∀ n x₁ s₁ x₂ s₂, x₁ ∈ Icc 0 1 → s₁ ∈ Icc 0 S → x₂ ∈ Icc 0 1 → s₂ ∈ Icc 0 S →
      ‖f₀ n x₁ s₁ - f₀ n x₂ s₂‖ ≤ M₀ * √(dist (x₁, s₁) (x₂, s₂)))
    (hm₁ : ∀ n x₁ s₁ x₂ s₂, x₁ ∈ Icc 0 1 → s₁ ∈ Icc 0 S → x₂ ∈ Icc 0 1 → s₂ ∈ Icc 0 S →
      ‖f₁ n x₁ s₁ - f₁ n x₂ s₂‖ ≤ M₁ * √(dist (x₁, s₁) (x₂, s₂)))
    (hm₂ : ∀ n x₁ s₁ x₂ s₂, x₁ ∈ Icc 0 1 → s₁ ∈ Icc 0 S → x₂ ∈ Icc 0 1 → s₂ ∈ Icc 0 S →
      ‖f₂ n x₁ s₁ - f₂ n x₂ s₂‖ ≤ M₂ * √(dist (x₁, s₁) (x₂, s₂)))
    (hm₃ : ∀ n x₁ s₁ x₂ s₂, x₁ ∈ Icc 0 1 → s₁ ∈ Icc 0 S → x₂ ∈ Icc 0 1 → s₂ ∈ Icc 0 S →
      ‖f₃ n x₁ s₁ - f₃ n x₂ s₂‖ ≤ M₃ * √(dist (x₁, s₁) (x₂, s₂))) :
    ∃ (φ : ℕ → ℕ) (g₀ g₁ g₂ g₃ : ℝ → ℝ → ℂ), StrictMono φ ∧
      ContinuousOn (Function.uncurry g₀) (Icc 0 1 ×ˢ Icc 0 S) ∧
      ContinuousOn (Function.uncurry g₁) (Icc 0 1 ×ˢ Icc 0 S) ∧
      ContinuousOn (Function.uncurry g₂) (Icc 0 1 ×ˢ Icc 0 S) ∧
      ContinuousOn (Function.uncurry g₃) (Icc 0 1 ×ˢ Icc 0 S) ∧
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
        ‖f₀ (φ m) x s - g₀ x s‖ < ε ∧ ‖f₁ (φ m) x s - g₁ x s‖ < ε ∧
        ‖f₂ (φ m) x s - g₂ x s‖ < ε ∧ ‖f₃ (φ m) x s - g₃ x s‖ < ε) := by
  let K := ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 S)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let mkB (f : ℕ → ℝ → ℝ → ℂ)
      (hc : ∀ n, ContinuousOn (Function.uncurry (f n)) (Icc 0 1 ×ˢ Icc 0 S)) :
      ℕ → BoundedContinuousFunction K ℂ :=
    fun n ↦ BoundedContinuousFunction.mkOfCompact
      ⟨fun p ↦ f n p.1.1 p.1.2, (continuousOn_iff_continuous_domRestrict.1 (hc n)).congr
        fun _ ↦ rfl⟩
  have mkEqui : ∀ (f : ℕ → ℝ → ℝ → ℂ) (M : ℝ)
      (hc : ∀ n, ContinuousOn (Function.uncurry (f n)) (Icc 0 1 ×ˢ Icc 0 S))
      (hm : ∀ n x₁ s₁ x₂ s₂, x₁ ∈ Icc 0 1 → s₁ ∈ Icc 0 S → x₂ ∈ Icc 0 1 → s₂ ∈ Icc 0 S →
        ‖f n x₁ s₁ - f n x₂ s₂‖ ≤ M * √(dist (x₁, s₁) (x₂, s₂))),
      Equicontinuous (fun n (p : K) ↦ mkB f hc n p) := fun f M hc hm ↦
    Metric.equicontinuous_of_continuity_modulus (fun r ↦ M * √r)
      (by simpa only [Real.sqrt_zero, mul_zero] using
        (Real.continuous_sqrt.const_mul M).tendsto 0)
      (fun n (p : K) ↦ mkB f hc n p) fun p₁ p₂ n ↦ by
        rw [dist_eq_norm]
        exact hm n p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2 p₁.2.1 p₁.2.2 p₂.2.1 p₂.2.2
  let F₀ := mkB f₀ hc₀; let F₁ := mkB f₁ hc₁; let F₂ := mkB f₂ hc₂; let F₃ := mkB f₃ hc₃
  obtain ⟨G₀, φ₀, hφ₀, ht₀⟩ := bcf_subseq_of_equicont
    (fun n p ↦ hb₀ n p.1.1 p.1.2 p.2.1 p.2.2) (mkEqui f₀ M₀ hc₀ hm₀)
  obtain ⟨G₁, φ₁, hφ₁, ht₁⟩ := bcf_subseq_of_equicont
    (fun n p ↦ hb₁ (φ₀ n) p.1.1 p.1.2 p.2.1 p.2.2) ((mkEqui f₁ M₁ hc₁ hm₁).comp φ₀)
  obtain ⟨G₂, φ₂, hφ₂, ht₂⟩ := bcf_subseq_of_equicont
    (fun n p ↦ hb₂ (φ₀ (φ₁ n)) p.1.1 p.1.2 p.2.1 p.2.2)
    (((mkEqui f₂ M₂ hc₂ hm₂).comp φ₀).comp φ₁)
  obtain ⟨G₃, φ₃, hφ₃, ht₃⟩ := bcf_subseq_of_equicont
    (fun n p ↦ hb₃ (φ₀ (φ₁ (φ₂ n))) p.1.1 p.1.2 p.2.1 p.2.2)
    ((((mkEqui f₃ M₃ hc₃ hm₃).comp φ₀).comp φ₁).comp φ₂)
  let φ := φ₀ ∘ φ₁ ∘ φ₂ ∘ φ₃
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp (hφ₂.comp hφ₃))
  have ht₀' : Tendsto (F₀ ∘ φ) atTop (𝓝 G₀) :=
    ht₀.comp ((hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop)
  have ht₁' : Tendsto (F₁ ∘ φ) atTop (𝓝 G₁) := ht₁.comp ((hφ₂.comp hφ₃).tendsto_atTop)
  have ht₂' : Tendsto (F₂ ∘ φ) atTop (𝓝 G₂) := ht₂.comp hφ₃.tendsto_atTop
  let evalG (G : BoundedContinuousFunction K ℂ) : ℝ → ℝ → ℂ := fun x s ↦
    G ⟨(Set.projIcc 0 1 zero_le_one x, Set.projIcc 0 S hS.le s),
      ⟨(Set.projIcc 0 1 zero_le_one x).2, (Set.projIcc 0 S hS.le s).2⟩⟩
  have evalG_cont : ∀ G : BoundedContinuousFunction K ℂ,
      ContinuousOn (Function.uncurry (evalG G)) (Icc 0 1 ×ˢ Icc 0 S) :=
    fun G ↦ (G.continuous.comp (Continuous.subtype_mk ((continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst)).prodMk (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_snd))) _)).continuousOn
  have evalG_eq : ∀ G : BoundedContinuousFunction K ℂ,
      ∀ x (hx : x ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc 0 S),
      G ⟨(x, s), ⟨hx, hs⟩⟩ = evalG G x s := fun G x hx s hs ↦ by
    dsimp only [evalG]; congr 1
    ext <;> simp [Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem hS.le hs]
  refine ⟨φ, evalG G₀, evalG G₁, evalG G₂, evalG G₃, hφ, evalG_cont G₀, evalG_cont G₁,
    evalG_cont G₂, evalG_cont G₃, fun ε hε ↦ ?_⟩
  obtain ⟨M₀', hM₀'⟩ := unif_of_bcf_tendsto ht₀' (fun _ _ _ _ _ ↦ rfl) (evalG_eq G₀) ε hε
  obtain ⟨M₁', hM₁'⟩ := unif_of_bcf_tendsto ht₁' (fun _ _ _ _ _ ↦ rfl) (evalG_eq G₁) ε hε
  obtain ⟨M₂', hM₂'⟩ := unif_of_bcf_tendsto ht₂' (fun _ _ _ _ _ ↦ rfl) (evalG_eq G₂) ε hε
  obtain ⟨M₃', hM₃'⟩ := unif_of_bcf_tendsto ht₃ (fun _ _ _ _ _ ↦ rfl) (evalG_eq G₃) ε hε
  refine ⟨max (max M₀' M₁') (max M₂' M₃'), fun m hm x hx s hs ↦
    ⟨hM₀' m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm) x hx s hs,
     hM₁' m (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm) x hx s hs,
     hM₂' m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm) x hx s hs,
     hM₃' m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm) x hx s hs⟩⟩

theorem integral_eq_sub_of_unif_tendsto_deriv {a b : ℝ} (hab : a ≤ b)
    {Fₙ Gₙ : ℕ → ℝ → ℂ} {F G : ℝ → ℂ}
    (hGc : ContinuousOn G (Icc a b))
    (hFnc : ∀ n, ContinuousOn (Fₙ n) (Icc a b)) (hGnc : ∀ n, ContinuousOn (Gₙ n) (Icc a b))
    (hd : ∀ n, ∀ x ∈ Ioo a b, HasDerivAt (Fₙ n) (Gₙ n x) x)
    (hlimF : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Icc a b, ‖Fₙ n x - F x‖ < ε)
    (hlimG : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Icc a b, ‖Gₙ n x - G x‖ < ε) :
    F b - F a = ∫ x in a..b, G x := by
  have hzero : ‖(F b - F a) - ∫ x in a..b, G x‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    let L := max 1 (b - a)
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨N₁, hN₁⟩ := hlimF (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hlimG (ε / (3 * L)) (by positivity)
    let n := max N₁ N₂
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hFnc n) (hd n)
      ((hGnc n).intervalIntegrable_of_Icc hab)
    have hint : ‖(∫ x in a..b, Gₙ n x) - ∫ x in a..b, G x‖ ≤ ε / 3 := by
      rw [← intervalIntegral.integral_sub ((hGnc n).intervalIntegrable_of_Icc hab)
        (hGc.intervalIntegrable_of_Icc hab)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (3 * L))
        fun x hx ↦ ?_).trans ?_
      · rw [uIoc_of_le hab] at hx
        exact (hN₂ n (le_max_right _ _) x ⟨hx.1.le, hx.2⟩).le
      · rw [abs_of_nonneg (sub_nonneg.2 hab)]
        calc (ε / (3 * L)) * (b - a) ≤ (ε / (3 * L)) * L :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          _ = ε / 3 := by field_simp [hL.ne']
    have hb := hN₁ n (le_max_left _ _) b (right_mem_Icc.2 hab)
    have ha := hN₁ n (le_max_left _ _) a (left_mem_Icc.2 hab)
    have h1 := norm_add_le ((F b - Fₙ n b) + (Fₙ n a - F a))
      ((∫ x in a..b, Gₙ n x) - ∫ x in a..b, G x)
    have h2 := norm_add_le (F b - Fₙ n b) (Fₙ n a - F a)
    rw [show (F b - Fₙ n b) + (Fₙ n a - F a) + ((∫ x in a..b, Gₙ n x) - ∫ x in a..b, G x) =
        (F b - F a) - ∫ x in a..b, G x by rw [hftc]; ring] at h1
    rw [norm_sub_rev (F b)] at h2
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hzero)

theorem exists_subseq_inv_sqrt_lt {φ : ℕ → ℕ} (hφ : StrictMono φ) {N₀ : ℕ} (hN₀ : 0 < N₀)
    {S c₁ c₂ ε : ℝ} (hS : 0 < S) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hε : 0 < ε) :
    ∃ M, ∀ m ≥ M, c₁ * (S / (φ m + N₀ : ℕ)) + c₂ * √(S / (φ m + N₀ : ℕ)) < ε := by
  let A := c₁ * S + c₂ * √S
  obtain ⟨M, hM⟩ := exists_nat_gt ((A / ε) ^ 2)
  refine ⟨M, fun m hm ↦ ?_⟩
  let N : ℕ := φ m + N₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmN : (M : ℝ) ≤ N := by
    exact_mod_cast le_trans hm (le_trans (hφ.id_le m) (Nat.le_add_right _ _))
  have hgt : A / ε < √(N : ℝ) := Real.lt_sqrt_of_sq_lt (hM.trans_le hmN)
  have h1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
  have hsq : √(N : ℝ) ≤ N := by
    calc √(N : ℝ) = 1 * √(N : ℝ) := (one_mul _).symm
      _ ≤ √(N : ℝ) * √(N : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt hNpos.le
  have hN1 : S / N ≤ S / √(N : ℝ) := div_le_div_of_nonneg_left hS.le (Real.sqrt_pos.2 hNpos) hsq
  have hle : c₁ * (S / N) + c₂ * √(S / N) ≤ A / √(N : ℝ) := by
    rw [Real.sqrt_div hS.le]
    calc c₁ * (S / N) + c₂ * (√S / √(N : ℝ))
        ≤ c₁ * (S / √(N : ℝ)) + c₂ * (√S / √(N : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hN1 hc₁) le_rfl
      _ = A / √(N : ℝ) := by dsimp [A]; ring
  rcases eq_or_lt_of_le (show 0 ≤ A by dsimp [A]; positivity) with hA0 | hApos
  · exact hle.trans_lt (by rw [← hA0, zero_div]; exact hε)
  · refine hle.trans_lt ((div_lt_iff₀ (Real.sqrt_pos.2 hNpos)).2 ?_)
    have := (div_lt_iff₀ hε).1 hgt; nlinarith

theorem rothe_limit_int_bc {S C_D M_Dt B₀ : ℝ} {N₀ : ℕ} {φ : ℕ → ℕ}
    {U0fn U1fn U2fn U3fn D0fn : ℕ → ℕ → ℝ → ℂ} {u₀ : ℝ → ℂ} {w₀ w₁ w₂ w₃ w_t : ℝ → ℝ → ℂ}
    (hS : 0 < S) (hCD0 : 0 ≤ C_D) (hMt_D : 0 ≤ M_Dt) (hB₀ : 0 ≤ B₀) (hN₀ : 0 < N₀)
    (hφ : StrictMono φ)
    (hw1c : ContinuousOn (Function.uncurry w₁) (Icc 0 1 ×ˢ Icc 0 S))
    (hw2c : ContinuousOn (Function.uncurry w₂) (Icc 0 1 ×ˢ Icc 0 S))
    (hw3c : ContinuousOn (Function.uncurry w₃) (Icc 0 1 ×ˢ Icc 0 S))
    (hwtc : ContinuousOn (Function.uncurry w_t) (Icc 0 1 ×ˢ Icc 0 S))
    (hU_reg : ∀ n k, ContinuousOn (U0fn n k) (Icc 0 1) ∧ ContinuousOn (U1fn n k) (Icc 0 1) ∧
      ContinuousOn (U2fn n k) (Icc 0 1) ∧ ContinuousOn (U3fn n k) (Icc 0 1) ∧
      ∀ x ∈ Icc 0 1, HasDerivAt (U0fn n k) (U1fn n k x) x ∧
        HasDerivAt (U1fn n k) (U2fn n k x) x ∧ HasDerivAt (U2fn n k) (U3fn n k x) x)
    (hD_reg : ∀ n k, ContinuousOn (D0fn n k) (Icc 0 1))
    (hU0_init : ∀ n x, U0fn n 0 x = u₀ x)
    (hU_bc : ∀ n k, U0fn n k 0 = 0 ∧ U0fn n k 1 = 0 ∧ U1fn n k 1 = 0)
    (hstep : ∀ n x, x ∈ Icc 0 1 → ∀ k < n + N₀,
      U0fn n (k + 1) x - U0fn n k x = ((S / (n + N₀ : ℕ) : ℝ) : ℂ) * D0fn n (k + 1) x)
    (hD_pt : ∀ n k, k ≤ n + N₀ → ∀ x ∈ Icc 0 1, ‖D0fn n k x‖ ≤ C_D * B₀)
    (hD_grid : ∀ n k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n + N₀ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖D0fn n k₂ x - D0fn n k₁ x‖ ≤ M_Dt * √(((k₂ - k₁ : ℕ) : ℝ) * (S / (n + N₀ : ℕ))))
    (hlim : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 S,
      ‖linInterp S (φ m + N₀) (U0fn (φ m)) x s - w₀ x s‖ < ε ∧
      ‖linInterp S (φ m + N₀) (U1fn (φ m)) x s - w₁ x s‖ < ε ∧
      ‖linInterp S (φ m + N₀) (U2fn (φ m)) x s - w₂ x s‖ < ε ∧
      ‖linInterp S (φ m + N₀) (D0fn (φ m)) x s - w_t x s‖ < ε)
    (hlim3 : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 S,
      ‖linInterp S (φ m + N₀) (U3fn (φ m)) x s - w₃ x s‖ < ε) :
    (∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
      w₀ x s - w₀ 0 s = ∫ y in (0 : ℝ)..x, w₁ y s ∧
      w₁ x s - w₁ 0 s = ∫ y in (0 : ℝ)..x, w₂ y s ∧
      w₂ x s - w₂ 0 s = ∫ y in (0 : ℝ)..x, w₃ y s ∧
      w₀ x s - u₀ x = ∫ u in (0 : ℝ)..s, w_t x u) ∧
    (∀ s ∈ Icc 0 S, w₀ 0 s = 0 ∧ w₀ 1 s = 0 ∧ w₁ 1 s = 0) ∧
    (∀ x ∈ Icc 0 1, w₀ x 0 = u₀ x) := by
  have hslice_cont : ∀ (g : ℝ → ℝ → ℂ) {x s : ℝ}, ContinuousOn (Function.uncurry g)
      (Icc 0 1 ×ˢ Icc 0 S) → s ∈ Icc 0 S → x ∈ Icc 0 1 →
      ContinuousOn (fun y ↦ g y s) (Icc 0 x) := fun g _ _ hg hs hx ↦
    hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦
      ⟨Icc_subset_Icc_right hx.2 hy, hs⟩
  have hsp : ∀ (Fₙ Gₙ : ℕ → ℕ → ℝ → ℂ) (F G : ℝ → ℝ → ℂ),
      ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ Icc 0 S) →
      (∀ n k, ContinuousOn (Fₙ n k) (Icc 0 1) ∧ ContinuousOn (Gₙ n k) (Icc 0 1)) →
      (∀ n k, k ≤ n + N₀ → ∀ y ∈ Icc 0 1, HasDerivAt (Fₙ n k) (Gₙ n k y) y) →
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ y ∈ Icc 0 1, ∀ r ∈ Icc 0 S,
        ‖linInterp S (φ m + N₀) (Fₙ (φ m)) y r - F y r‖ < ε) →
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ y ∈ Icc 0 1, ∀ r ∈ Icc 0 S,
        ‖linInterp S (φ m + N₀) (Gₙ (φ m)) y r - G y r‖ < ε) →
      ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S, F x s - F 0 s = ∫ y in (0 : ℝ)..x, G y s :=
    fun Fₙ Gₙ F G hGc hc_fg hd_fg hF_lim hG_lim x hx s hs ↦
      integral_eq_sub_of_unif_tendsto_deriv hx.1 (hslice_cont G hGc hs hx)
        (fun m ↦ (continuousOn_linInterp S (φ m + N₀) _ fun k _ ↦ (hc_fg (φ m) k).1).comp
          (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦
            ⟨Icc_subset_Icc_right hx.2 hy, hs⟩)
        (fun m ↦ (continuousOn_linInterp S (φ m + N₀) _ fun k _ ↦ (hc_fg (φ m) k).2).comp
          (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦
            ⟨Icc_subset_Icc_right hx.2 hy, hs⟩)
        (fun m y hy ↦ hasDerivAt_linInterp_x (φ m + N₀) fun k hk ↦
          hd_fg (φ m) k hk y ⟨hy.1.le, hy.2.le.trans hx.2⟩)
        (fun ε hε ↦ let ⟨M, hM⟩ := hF_lim ε hε
          ⟨M, fun m hm y hy ↦ hM m hm y (Icc_subset_Icc_right hx.2 hy) s hs⟩)
        (fun ε hε ↦ let ⟨M, hM⟩ := hG_lim ε hε
          ⟨M, fun m hm y hy ↦ hM m hm y (Icc_subset_Icc_right hx.2 hy) s hs⟩)
  have ht_int : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S, w₀ x s - u₀ x = ∫ u in (0 : ℝ)..s, w_t x u := by
    intro x hx s hs
    refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (norm_nonneg _)))
    let L := max 1 S; have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨M₁, hM₁⟩ := hlim (ε / 3) (by positivity)
    obtain ⟨M₂, hM₂⟩ := hlim (ε / (3 * L)) (by positivity)
    obtain ⟨M₃, hM₃⟩ := exists_subseq_inv_sqrt_lt hφ hN₀ hS
      (show 0 ≤ 2 * C_D * B₀ by positivity) (show 0 ≤ 3 * S * M_Dt by positivity)
      (show 0 < ε / 3 by positivity)
    let m := max (max M₁ M₂) M₃; let n := φ m; let N := n + N₀
    have hN : 0 < N := by omega
    have hscheme := linInterp_U_sub_integral_D_le hS hCD0 hMt_D hB₀ hN hs (hstep n x hx)
      (fun k hk ↦ hD_pt n k hk x hx) (fun k₁ k₂ h12 h2N ↦ hD_grid n k₁ k₂ h12 h2N x hx)
    rw [hU0_init n x] at hscheme
    have h1 : ‖w₀ x s - linInterp S N (U0fn n) x s‖ < ε / 3 := by
      rw [norm_sub_rev]; exact (hM₁ m ((le_max_left _ _).trans (le_max_left _ _)) x hx s hs).1
    have h2 : ‖(∫ u in (0 : ℝ)..s, linInterp S N (D0fn n) x u) -
        ∫ u in (0 : ℝ)..s, w_t x u‖ ≤ ε / 3 := by
      have hd0c : ContinuousOn (fun u ↦ linInterp S N (D0fn n) x u) (Icc 0 s) :=
        (continuousOn_linInterp S N (D0fn n) fun k _ ↦ hD_reg n k).comp
          (continuousOn_const.prodMk continuousOn_id)
          fun _ hu' ↦ ⟨hx, Icc_subset_Icc_right hs.2 hu'⟩
      have hwt_slice : ContinuousOn (fun u ↦ w_t x u) (Icc 0 s) :=
        hwtc.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hu' ↦ ⟨hx, Icc_subset_Icc_right hs.2 hu'⟩
      rw [← intervalIntegral.integral_sub (hd0c.intervalIntegrable_of_Icc hs.1)
        (hwt_slice.intervalIntegrable_of_Icc hs.1)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (3 * L))
        fun u hu' ↦ ?_).trans ?_
      · rw [uIoc_of_le hs.1] at hu'
        exact (hM₂ m ((le_max_right _ _).trans (le_max_left _ _))
          x hx u ⟨hu'.1.le, hu'.2.trans hs.2⟩).2.2.2.le
      · rw [sub_zero, abs_of_nonneg hs.1]
        calc (ε / (3 * L)) * s ≤ (ε / (3 * L)) * L :=
              mul_le_mul_of_nonneg_left (hs.2.trans (le_max_right _ _)) (by positivity)
          _ = ε / 3 := by field_simp [hL.ne']
    have h3 := (hscheme.trans_eq (by ring)).trans_lt (hM₃ m (le_max_right _ _))
    have htri : ‖(w₀ x s - u₀ x) - ∫ u in (0 : ℝ)..s, w_t x u‖ ≤
        ‖w₀ x s - linInterp S N (U0fn n) x s‖ +
        ‖(linInterp S N (U0fn n) x s - u₀ x) - ∫ u in (0 : ℝ)..s, linInterp S N (D0fn n) x u‖ +
        ‖(∫ u in (0 : ℝ)..s, linInterp S N (D0fn n) x u) - ∫ u in (0 : ℝ)..s, w_t x u‖ := by
      have hsub1 : (w₀ x s - u₀ x) - ∫ u in (0 : ℝ)..s, w_t x u =
          (w₀ x s - linInterp S N (U0fn n) x s) +
            ((linInterp S N (U0fn n) x s - u₀ x) - ∫ u in (0 : ℝ)..s, w_t x u) := by ring
      have hsub2 : (linInterp S N (U0fn n) x s - u₀ x) - ∫ u in (0 : ℝ)..s, w_t x u =
          ((linInterp S N (U0fn n) x s - u₀ x) - ∫ u in (0 : ℝ)..s, linInterp S N (D0fn n) x u) +
            ((∫ u in (0 : ℝ)..s, linInterp S N (D0fn n) x u) -
              ∫ u in (0 : ℝ)..s, w_t x u) := by ring
      calc ‖(w₀ x s - u₀ x) - ∫ u in (0 : ℝ)..s, w_t x u‖
          ≤ ‖w₀ x s - linInterp S N (U0fn n) x s‖ +
              ‖(linInterp S N (U0fn n) x s - u₀ x) - ∫ u in (0 : ℝ)..s, w_t x u‖ := by
            rw [hsub1]; exact norm_add_le _ _
        _ ≤ _ := by
            rw [hsub2]
            have hna := norm_add_le
              ((linInterp S N (U0fn n) x s - u₀ x) - ∫ u in (0 : ℝ)..s, linInterp S N (D0fn n) x u)
              ((∫ u in (0 : ℝ)..s, linInterp S N (D0fn n) x u) - ∫ u in (0 : ℝ)..s, w_t x u)
            linarith [hna]
    linarith
  have hz : ∀ (fn : ℕ → ℕ → ℝ → ℂ) (g : ℝ → ℝ → ℂ) (x₀ : ℝ) (s : ℝ),
      x₀ ∈ Icc (0 : ℝ) 1 → s ∈ Icc 0 S → (∀ n k, fn n k x₀ = 0) →
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ y ∈ Icc 0 1, ∀ r ∈ Icc 0 S,
        ‖linInterp S (φ m + N₀) (fn (φ m)) y r - g y r‖ < ε) → g x₀ s = 0 :=
    fun fn g x₀ s hx₀ hs hfn hgt ↦ norm_eq_zero.1 <| le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨M, hM⟩ := hgt ε hε
        have h0 : linInterp S (φ M + N₀) (fn (φ M)) x₀ s = 0 :=
          linInterp_eq_zero fun k _ ↦ hfn (φ M) k
        have h1 := hM M le_rfl x₀ hx₀ s hs
        rw [h0, zero_sub, norm_neg] at h1; exact h1.le.trans_eq (zero_add ε).symm)
      (norm_nonneg _)
  refine ⟨fun x hx s hs ↦ ⟨
    hsp U0fn U1fn w₀ w₁ hw1c (fun n k ↦ ⟨(hU_reg n k).1, (hU_reg n k).2.1⟩)
      (fun n k _ y hy ↦ ((hU_reg n k).2.2.2.2 y hy).1)
      (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε; ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).1⟩)
      (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε; ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).2.1⟩)
      x hx s hs,
    hsp U1fn U2fn w₁ w₂ hw2c (fun n k ↦ ⟨(hU_reg n k).2.1, (hU_reg n k).2.2.1⟩)
      (fun n k _ y hy ↦ ((hU_reg n k).2.2.2.2 y hy).2.1)
      (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε; ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).2.1⟩)
      (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε; ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).2.2.1⟩)
      x hx s hs,
    hsp U2fn U3fn w₂ w₃ hw3c (fun n k ↦ ⟨(hU_reg n k).2.2.1, (hU_reg n k).2.2.2.1⟩)
      (fun n k _ y hy ↦ ((hU_reg n k).2.2.2.2 y hy).2.2)
      (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε; ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).2.2.1⟩)
      hlim3 x hx s hs,
    ht_int x hx s hs⟩,
    fun s hs ↦ ⟨
      hz U0fn w₀ 0 s (left_mem_Icc.2 zero_le_one) hs (fun n k ↦ (hU_bc n k).1)
        (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε; ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).1⟩),
      hz U0fn w₀ 1 s (right_mem_Icc.2 zero_le_one) hs (fun n k ↦ (hU_bc n k).2.1)
        (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε; ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).1⟩),
      hz U1fn w₁ 1 s (right_mem_Icc.2 zero_le_one) hs (fun n k ↦ (hU_bc n k).2.2)
        (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε
          ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).2.1⟩)⟩,
    fun x hx ↦ sub_eq_zero.1 <| norm_eq_zero.1 <| le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨M, hM⟩ := hlim ε hε
        have h0 : linInterp S (φ M + N₀) (U0fn (φ M)) x 0 = u₀ x := by
          rw [← gridTime_zero S hS.le (φ M + N₀), linInterp_grid hS (by omega) (Nat.zero_le _),
            hU0_init]
        have h1 := (hM M le_rfl x hx 0 (left_mem_Icc.2 hS.le)).1
        rw [h0, norm_sub_rev] at h1; exact h1.le.trans_eq (zero_add ε).symm)
      (norm_nonneg _)⟩

end CompactnessAndLimits
end Papers.arxiv_2406_18793
