module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import Mathlib.Topology.Baire.Lemmas
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.ScatteringStability

/-!
# Arbitrarily Slow Scattering Energy Propagation and Residual Category Results

Approximate super-additivity of the scattering energy remainder $W_N[\Psi]$ on nearly
frequency-separated signals (Lemma 2.1), existence of signals with arbitrarily slow energy decay
(Theorem 2.2), and residual genericity of signals violating any prescribed decay rate
(Proposition 2.3) for `arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.approxAdditivityEps`: tolerance remainder term
  $\varepsilon_k = (k + 1)\eta_k + \sum_{j = k + 1}^\infty \eta_j$.
* `Papers.arxiv_2406_05121.approx_additivity`,
  `Papers.arxiv_2406_05121.approx_additivity_simplified`: approximate super-additivity of
  $W_N[\Psi]$ on nearly orthogonal, frequency-separated signal series (Lemma 2.1).
* `Papers.arxiv_2406_05121.arbitrarily_slow_energyRemainder`: construction of signals
  achieving arbitrarily slow energy propagation $W_N[\Psi](f_E) \ge \delta E_N$ (Theorem 2.2).
* `Papers.arxiv_2406_05121.dense_not_mem_decayRateSet`: Baire-category density of signals
  with $W_N[\Psi](f) \notin \mathcal{O}(E_N)$ (Proposition 2.3).

## Source correspondence

* Lemma 2.1 (`\label{lem: approx additivity}`, `ACHA_FuGe25.tex`, lines 648–731).
* Theorem 2.2 (`\label{thm: Arbitrarily slow convergence of W_N}`,
  `ACHA_FuGe25.tex`, lines 735–811).
* Proposition 2.3 (`\label{prop: density of adversarial examples}`,
  `ACHA_FuGe25.tex`, lines 817–849).

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology InnerProductSpace

/-! ### Tolerance Sequence and Approximate Super-Additivity (Lemma 2.1) -/

/-- Tolerance remainder sequence
$\varepsilon_k(\eta) = (k + 1) \eta_k + \sum_{j=k+1}^\infty \eta_j$ controlling cross-layer
interference in Lemma 2.1. -/
def approxAdditivityEps (η : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * η k + ∑' j : ℕ, η (k + 1 + j)

/-- Unapplied definitional unfolding of `approxAdditivityEps`. -/
theorem approxAdditivityEps_def (η : ℕ → ℝ) :
    approxAdditivityEps η = fun k : ℕ ↦ ((k : ℝ) + 1) * η k + ∑' j : ℕ, η (k + 1 + j) := by
  rfl

/-- Applied definitional identity for `approxAdditivityEps`. -/
@[simp]
theorem approxAdditivityEps_apply (η : ℕ → ℝ) (k : ℕ) :
    approxAdditivityEps η k = ((k : ℝ) + 1) * η k + ∑' j : ℕ, η (k + 1 + j) := by
  rfl

private lemma modulusL2_smul_of_nonneg {d : ℕ} (c : ℂ) (g : L2Signal d) :
    modulusL2 (c • g) = ((‖c‖ : ℝ) : ℂ) • modulusL2 g := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_modulusL2 (c • g), Lp.coeFn_smul c g,
    Lp.coeFn_smul ((‖c‖ : ℝ) : ℂ) (modulusL2 g), coeFn_modulusL2 g] with x hm1 hs1 hs2 hm2
  rw [hm1, hs1, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.ofReal_mul, hs2, Pi.smul_apply,
    hm2, smul_eq_mul]

private lemma pathPropagator_smul_nonneg {d : ℕ} (r : ℝ) (hr : 0 ≤ r) (q : ScatPath d)
    (h : L2Signal d) :
    pathPropagator q (((r : ℝ) : ℂ) • h) = ((r : ℝ) : ℂ) • pathPropagator q h := by
  induction q generalizing h with
  | nil => simp only [pathPropagator_nil]
  | cons ψ q ih =>
    have hstep : stepPropagator ψ (((r : ℝ) : ℂ) • h) =
        ((r : ℝ) : ℂ) • stepPropagator ψ h := by
      rw [stepPropagator_apply, stepPropagator_apply, convL2_smul, modulusL2_smul_of_nonneg,
        Complex.norm_real, Real.norm_of_nonneg hr]
    simp only [pathPropagator_cons, hstep, ih]

private lemma energyRemainder_smul_norm {d : ℕ} (Φ : Set (FilterFun d)) (M : ℕ) (c : ℂ)
    (h : L2Signal d) :
    energyRemainder Φ M (((‖c‖ : ℝ) : ℂ) • h) = ‖c‖ ^ 2 * energyRemainder Φ M h := by
  rw [energyRemainder_def, energyRemainder_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [pathPropagator_smul_nonneg ‖c‖ (norm_nonneg c), norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg c), mul_pow]

private lemma norm_sq_finset_sum_le {d : ℕ} (f : ℕ → L2Signal d) (a : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ k ∈ s, a k • f k‖ ^ 2 ≤
      ∑ p ∈ s ×ˢ s, ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖ := by
  have hre : ‖∑ k ∈ s, a k • f k‖ ^ 2 =
      (⟪∑ k ∈ s, a k • f k, ∑ j ∈ s, a j • f j⟫_ℂ).re := by
    change _ = RCLike.re ⟪∑ k ∈ s, a k • f k, ∑ k ∈ s, a k • f k⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hre, sum_inner, Complex.re_sum]
  conv_rhs => rw [Finset.sum_product' (f := fun k j ↦ ‖a k‖ * ‖a j‖ * ‖⟪f k, f j⟫_ℂ‖)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ ↦ (Complex.re_le_norm _).trans ?_
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, mul_assoc]

private lemma summable_series_of_prod_inner {d : ℕ} (f : ℕ → L2Signal d) (a : ℕ → ℂ)
    (hi : Summable (fun p : ℕ × ℕ ↦ ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖)) :
    Summable (fun k : ℕ ↦ a k • f k) ∧
      ‖∑' k : ℕ, a k • f k‖ ^ 2 ≤ ∑' p : ℕ × ℕ, ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖ := by
  let g : ℕ × ℕ → ℝ := fun p ↦ ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖
  have hsumm : Summable (fun k : ℕ ↦ a k • f k) := by
    rw [summable_iff_vanishing]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨S₀, hS₀⟩ := Filter.mem_atTop_sets.mp ((tendsto_order.mp (hi.hasSum :
      Tendsto (fun s : Finset (ℕ × ℕ) ↦ ∑ p ∈ s, g p) atTop (𝓝 (∑' p, g p)))).1
      (∑' p, g p - ε ^ 2) (sub_lt_self _ (sq_pos_of_pos hε)))
    refine ⟨S₀.image Prod.fst ∪ S₀.image Prod.snd, fun t ht ↦ hball ?_⟩
    rw [mem_ball_zero_iff]
    have hdisj : Disjoint (t ×ˢ t) S₀ := Finset.disjoint_left.mpr fun ⟨k, _⟩ hkj hS ↦
      Finset.disjoint_left.mp ht (Finset.mem_product.mp hkj).1
        (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hS))
    have hle_tsum : ∑ p ∈ t ×ˢ t ∪ S₀, g p ≤ ∑' p, g p :=
      hi.sum_le_tsum _ (fun _ _ ↦ by positivity)
    rw [Finset.sum_union hdisj] at hle_tsum
    have hlt_eps_sq : ∑ p ∈ t ×ˢ t, g p < ε ^ 2 := by
      have h1 : ∑' p, g p - ε ^ 2 < ∑ p ∈ S₀, g p := hS₀ S₀ Subset.rfl
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((norm_sq_finset_sum_le f a t).trans_lt hlt_eps_sq)
  refine ⟨hsumm, le_of_tendsto (((continuous_norm.tendsto _).pow 2).comp
    hsumm.hasSum.tendsto_sum_nat) (Eventually.of_forall fun N ↦ ?_)⟩
  exact (norm_sq_finset_sum_le f a (Finset.range N)).trans
    (hi.sum_le_tsum _ fun _ _ ↦ by positivity)

private lemma sum_toFinset_eq_tsum_subtype {α : Type*} {S : Set α} (hS : S.Finite) (g : α → ℝ) :
    ∑ x ∈ hS.toFinset, g x = ∑' x : S, g x.1 := by
  let e : hS.toFinset ≃ S :=
    ⟨fun x ↦ ⟨x.1, hS.mem_toFinset.mp x.2⟩, fun x ↦ ⟨x.1, hS.mem_toFinset.mpr x.2⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Finset.sum_coe_sort hS.toFinset g,
    ← (hasSum_fintype (fun x : hS.toFinset ↦ g x.1)).tsum_eq]
  exact e.tsum_eq (fun x : S ↦ g x.1)

private lemma sum_finset_le_tsum_subtype {α : Type*} {S : Set α} {u : α → ℝ}
    (hsumm : Summable fun x : S ↦ u x.1) (hnn : ∀ x, 0 ≤ u x) {s : Finset α}
    (hs : ∀ x ∈ s, x ∈ S) :
    ∑ x ∈ s, u x ≤ ∑' x : S, u x.1 := by
  let emb : s ↪ S := ⟨fun x ↦ ⟨x.1, hs x.1 x.2⟩,
    fun x y h ↦ Subtype.ext (congrArg (Subtype.val : S → α) h)⟩
  have hsum_eq : ∑ x ∈ s, u x = ∑ x ∈ s.attach.map emb, u x.1 := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach s u).symm
  rw [hsum_eq]
  exact hsumm.sum_le_tsum _ fun _ _ ↦ hnn _

private lemma summable_subtype_mono {α : Type*} {S T : Set α} {u : α → ℝ}
    (hST : S ⊆ T) (hT : Summable fun x : T ↦ u x.1) :
    Summable fun x : S ↦ u x.1 :=
  hT.comp_injective (Set.inclusion_injective hST)

private lemma sum_toFinset_add_tsum_sdiff {α : Type*} {S T : Set α} {u : α → ℝ}
    (hS : S.Finite) (hST : S ⊆ T) (hT : Summable fun x : T ↦ u x.1) :
    (∑ x ∈ hS.toFinset, u x) + ∑' x : ↥(T \ S), u x.1 = ∑' x : T, u x.1 := by
  classical
  let emb : hS.toFinset ↪ T := ⟨fun x ↦ ⟨x.1, hST (hS.mem_toFinset.mp x.2)⟩,
    fun x y h ↦ Subtype.ext (congrArg (Subtype.val : T → α) h)⟩
  let sT : Finset T := hS.toFinset.attach.map emb
  have hsum_eq : ∑ x ∈ sT, u x.1 = ∑ x ∈ hS.toFinset, u x := by
    rw [Finset.sum_map]
    exact Finset.sum_attach hS.toFinset u
  let e : ↥(sT : Set T)ᶜ ≃ ↥(T \ S) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, fun hmem ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨⟨x.1.1, hS.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, rfl⟩))⟩,
     fun x ↦ ⟨⟨x.1, x.2.1⟩, fun hmem ↦ by
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hmem) with ⟨⟨y, hy⟩, _, hy_eq⟩
        exact x.2.2 (hS.mem_toFinset.mp (congrArg Subtype.val hy_eq ▸ hy))⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hcompl_eq : ∑' x : ↥(sT : Set T)ᶜ, u x.1 = ∑' x : ↥(T \ S), u x.1 :=
    e.tsum_eq fun x : ↥(T \ S) ↦ u x.1
  rw [← hsum_eq, ← hcompl_eq]
  exact hT.sum_add_tsum_compl (s := sT)

private lemma step_term_lower_bound {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : ℕ → L2Signal d) (η : ℕ → ℝ) (hη_pos : ∀ k, 0 < η k)
    (hη_summ : Summable η) (a : ℕ → ℂ) (ha_l2 : Summable (fun k ↦ ‖a k‖ ^ 2))
    (Ψsub : ℕ → Set (FilterFun d)) (hiii_sub : ∀ k, (Ψsub k).Finite ∧ Ψsub k ⊆ Ψ)
    (hiii_disj : Pairwise (fun j k ↦ Disjoint (Ψsub j) (Ψsub k)))
    (hiv : ∀ k, ∑' ψ : ↥(Ψ \ Ψsub k), ‖convL2 (f k) ψ.1‖ ^ 2 ≤ η k)
    (hv : ∀ k j, j < k → ∑' ψ : ↥(Ψsub k), ‖convL2 (f j) ψ.1‖ ^ 2 ≤ η k)
    {fLim : L2Signal d} (hfLim : HasSum (fun k : ℕ ↦ a k • f k) fLim) (M k : ℕ) :
    ‖a k‖ ^ 2 / 2 * energyRemainder Ψ (M + 1) (f k) -
        2 * (∑' m : ℕ, ‖a m‖ ^ 2) * approxAdditivityEps η k ≤
      ∑ ψ ∈ (hiii_sub k).1.toFinset, energyRemainder Ψ M (stepPropagator ψ fLim) := by
  classical
  let s : Finset (FilterFun d) := (hiii_sub k).1.toFinset
  have hsum_half := Finset.sum_le_sum fun ψ (_ : ψ ∈ s) ↦
    half_energyRemainder_sub_norm_sq_le χ Ψ (Set.subset_insert χ Ψ) M
      (stepPropagator ψ fLim) (stepPropagator ψ (a k • f k))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_half
  have hterm1 : (∑ ψ ∈ s, energyRemainder Ψ M (stepPropagator ψ (a k • f k))) =
      ‖a k‖ ^ 2 * ∑ ψ ∈ s, energyRemainder Ψ M (stepPropagator ψ (f k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [stepPropagator_apply, convL2_smul, modulusL2_smul_of_nonneg, ← stepPropagator_apply,
      energyRemainder_smul_norm]
  have hstep_sq : ∀ g : L2Signal d, Summable (fun ψ : Ψ ↦ ‖stepPropagator ψ.1 g‖ ^ 2) :=
    fun g ↦ (summable_stepPropagator_norm_sq χ Ψ (Set.subset_insert χ Ψ) g).1
  have hrem_summ : Summable fun ψ : Ψ ↦ energyRemainder Ψ M (stepPropagator ψ.1 (f k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ M _)
      (fun ψ ↦ (energyRemainder_le_norm_sq χ Ψ (Set.subset_insert χ Ψ) M _).trans_eq
        (by rw [stepPropagator_apply, norm_modulusL2])) (hstep_sq (f k))
  have hrec_fk :
      (∑ ψ ∈ s, energyRemainder Ψ M (stepPropagator ψ (f k))) +
        ∑' ψ : ↥(Ψ \ Ψsub k), energyRemainder Ψ M (stepPropagator ψ.1 (f k)) =
      energyRemainder Ψ (M + 1) (f k) := by
    rw [energyRemainder_succ_cons χ Ψ (Set.subset_insert χ Ψ) M (f k)]
    exact sum_toFinset_add_tsum_sdiff (hiii_sub k).1 (hiii_sub k).2 hrem_summ
  have hcompl_le : (∑' ψ : ↥(Ψ \ Ψsub k), energyRemainder Ψ M (stepPropagator ψ.1 (f k))) ≤
      η k := by
    have hsumm_conv : Summable (fun ψ : ↥(Ψ \ Ψsub k) ↦ ‖convL2 (f k) ψ.1‖ ^ 2) :=
      (summable_subtype_mono (u := fun ψ : FilterFun d ↦ ‖stepPropagator ψ (f k)‖ ^ 2)
        Set.sdiff_subset (hstep_sq (f k))).congr fun _ ↦ by
          rw [stepPropagator_apply, norm_modulusL2]
    have hle_pt : ∀ ψ : ↥(Ψ \ Ψsub k),
        energyRemainder Ψ M (stepPropagator ψ.1 (f k)) ≤ ‖convL2 (f k) ψ.1‖ ^ 2 := fun ψ ↦
      (energyRemainder_le_norm_sq χ Ψ (Set.subset_insert χ Ψ) M _).trans_eq
        (by rw [stepPropagator_apply, norm_modulusL2])
    have hsumm_rem_sdiff :
        Summable (fun ψ : ↥(Ψ \ Ψsub k) ↦ energyRemainder Ψ M (stepPropagator ψ.1 (f k))) :=
      Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ M _) hle_pt hsumm_conv
    exact (hsumm_rem_sdiff.tsum_le_tsum hle_pt hsumm_conv).trans (hiv k)
  have hmain1 : ‖a k‖ ^ 2 / 2 * energyRemainder Ψ (M + 1) (f k) - ‖a k‖ ^ 2 / 2 * η k ≤
      (1 / 2 : ℝ) * ∑ ψ ∈ s, energyRemainder Ψ M (stepPropagator ψ (a k • f k)) := by
    rw [hterm1]
    have hmul := mul_le_mul_of_nonneg_left (show energyRemainder Ψ (M + 1) (f k) - η k ≤
      ∑ ψ ∈ s, energyRemainder Ψ M (stepPropagator ψ (f k)) by linarith) (sq_nonneg ‖a k‖)
    linarith
  have hrest_le :
      (∑ ψ ∈ s, ‖stepPropagator ψ fLim - stepPropagator ψ (a k • f k)‖ ^ 2) ≤
        2 * (∑' m : ℕ, ‖a m‖ ^ 2) * (k * η k + ∑' j : ℕ, η (k + 1 + j)) := by
    have hmod_le : ∀ ψ ∈ s, ‖stepPropagator ψ fLim - stepPropagator ψ (a k • f k)‖ ^ 2 ≤
        ‖convL2 fLim ψ - convL2 (a k • f k) ψ‖ ^ 2 := fun ψ _ ↦ by
      rw [stepPropagator_apply, stepPropagator_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_modulusL2_sub_le _ _) 2
    refine (Finset.sum_le_sum hmod_le).trans ?_
    have htend_fin : Tendsto (fun M' : ℕ ↦
        ∑ ψ ∈ s, ‖∑ j ∈ Finset.range M', convL2 (a j • f j) ψ - convL2 (a k • f k) ψ‖ ^ 2)
        atTop (𝓝 (∑ ψ ∈ s, ‖convL2 fLim ψ - convL2 (a k • f k) ψ‖ ^ 2)) := by
      refine tendsto_finsetSum s fun ψ _ ↦ ?_
      let T : L2Signal d →L[ℂ] L2Signal d := LinearMap.mkContinuous
        { toFun := fun g ↦ convL2 g ψ, map_add' := fun g₁ g₂ ↦ convL2_add g₁ g₂ ψ,
          map_smul' := fun c g ↦ convL2_smul c g ψ } (∫ x : Eucl d, ‖ψ.1 x‖)
        (fun g ↦ norm_convL2_le_l1 g ψ)
      exact ((continuous_norm.tendsto _).pow 2).comp
        (((hfLim.map T T.continuous).tendsto_sum_nat).sub tendsto_const_nhds)
    refine le_of_tendsto htend_fin (Filter.eventually_atTop.mpr ⟨k + 1, fun M' hM' ↦ ?_⟩)
    have hsplit : ∀ ψ ∈ s,
        ‖∑ j ∈ Finset.range M', convL2 (a j • f j) ψ - convL2 (a k • f k) ψ‖ ^ 2 ≤
          2 * (∑' m : ℕ, ‖a m‖ ^ 2) * ((∑ j ∈ Finset.range k, ‖convL2 (f j) ψ‖ ^ 2) +
            ∑ j ∈ Finset.range (M' - (k + 1)), ‖convL2 (f (k + 1 + j)) ψ‖ ^ 2) := by
      intro ψ _
      have hrange : Finset.range M' = insert k (Finset.range k ∪ Finset.Ico (k + 1) M') := by
        ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj1 : k ∉ Finset.range k ∪ Finset.Ico (k + 1) M' := by
        simp [Finset.mem_range, Finset.mem_Ico]
      have hdisj2 : Disjoint (Finset.range k) (Finset.Ico (k + 1) M') :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hsum_eq : ∑ j ∈ Finset.range M', convL2 (a j • f j) ψ - convL2 (a k • f k) ψ =
          (∑ j ∈ Finset.range k, a j • convL2 (f j) ψ) +
            ∑ j ∈ Finset.range (M' - (k + 1)), a (k + 1 + j) • convL2 (f (k + 1 + j)) ψ := by
        rw [hrange, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, add_sub_cancel_left]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ convL2_smul (a j) (f j) ψ
        · rw [Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ convL2_smul (a (k + 1 + j)) (f (k + 1 + j)) ψ
      rw [hsum_eq]
      have htri' : ‖(∑ j ∈ Finset.range k, a j • convL2 (f j) ψ) +
          ∑ j ∈ Finset.range (M' - (k + 1)), a (k + 1 + j) • convL2 (f (k + 1 + j)) ψ‖ ≤
          (∑ j ∈ Finset.range k, ‖a j‖ * ‖convL2 (f j) ψ‖) +
          ∑ j ∈ Finset.range (M' - (k + 1)), ‖a (k + 1 + j)‖ * ‖convL2 (f (k + 1 + j)) ψ‖ :=
        ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))).trans
          (add_le_add (Finset.sum_le_sum fun j _ ↦ (norm_smul _ _).le)
            (Finset.sum_le_sum fun j _ ↦ (norm_smul _ _).le))
      have hpow := pow_le_pow_left₀ (norm_nonneg _) htri' 2
      have hcs1 : (∑ j ∈ Finset.range k, ‖a j‖ * ‖convL2 (f j) ψ‖) ^ 2 ≤
          (∑' m : ℕ, ‖a m‖ ^ 2) * ∑ j ∈ Finset.range k, ‖convL2 (f j) ψ‖ ^ 2 :=
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right
          (ha_l2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hcs2 : (∑ j ∈ Finset.range (M' - (k + 1)),
          ‖a (k + 1 + j)‖ * ‖convL2 (f (k + 1 + j)) ψ‖) ^ 2 ≤
          (∑' m : ℕ, ‖a m‖ ^ 2) *
            ∑ j ∈ Finset.range (M' - (k + 1)), ‖convL2 (f (k + 1 + j)) ψ‖ ^ 2 := by
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rw [← Finset.sum_image (f := fun m : ℕ ↦ ‖a m‖ ^ 2) (g := fun j ↦ k + 1 + j)
          (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
        exact ha_l2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg ((∑ j ∈ Finset.range k, ‖a j‖ * ‖convL2 (f j) ψ‖) -
        ∑ j ∈ Finset.range (M' - (k + 1)), ‖a (k + 1 + j)‖ * ‖convL2 (f (k + 1 + j)) ψ‖)]
    refine (Finset.sum_le_sum hsplit).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : (∑ ψ ∈ s, ∑ j ∈ Finset.range k, ‖convL2 (f j) ψ‖ ^ 2) ≤ (k : ℝ) * η k := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ Finset.range k, ∑ ψ ∈ s, ‖convL2 (f j) ψ‖ ^ 2
          ≤ ∑ _j ∈ Finset.range k, η k := Finset.sum_le_sum fun j hj ↦ by
            rw [sum_toFinset_eq_tsum_subtype (hiii_sub k).1 (fun ψ ↦ ‖convL2 (f j) ψ‖ ^ 2)]
            exact hv k j (Finset.mem_range.mp hj)
        _ = (k : ℝ) * η k := by simp
    have hsum2 : (∑ ψ ∈ s, ∑ j ∈ Finset.range (M' - (k + 1)), ‖convL2 (f (k + 1 + j)) ψ‖ ^ 2) ≤
        ∑' j : ℕ, η (k + 1 + j) := by
      rw [Finset.sum_comm]
      have hterm : ∀ j : ℕ, (∑ ψ ∈ s, ‖convL2 (f (k + 1 + j)) ψ‖ ^ 2) ≤ η (k + 1 + j) := by
        intro j
        have hsumm_diff :
            Summable (fun ψ : ↥(Ψ \ Ψsub (k + 1 + j)) ↦ ‖convL2 (f (k + 1 + j)) ψ.1‖ ^ 2) :=
          (summable_subtype_mono
            (u := fun ψ : FilterFun d ↦ ‖stepPropagator ψ (f (k + 1 + j))‖ ^ 2)
            Set.sdiff_subset (hstep_sq (f (k + 1 + j)))).congr fun _ ↦ by
              rw [stepPropagator_apply, norm_modulusL2]
        have hs_mem : ∀ ψ ∈ s, ψ ∈ Ψ \ Ψsub (k + 1 + j) := fun ψ hψ ↦
          ⟨(hiii_sub k).2 ((hiii_sub k).1.mem_toFinset.mp hψ),
           Set.disjoint_left.mp (hiii_disj (by omega)) ((hiii_sub k).1.mem_toFinset.mp hψ)⟩
        exact (sum_finset_le_tsum_subtype
          (u := fun ψ : FilterFun d ↦ ‖convL2 (f (k + 1 + j)) ψ‖ ^ 2)
          hsumm_diff (fun _ ↦ sq_nonneg _) hs_mem).trans (hiv (k + 1 + j))
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans
        ((hη_summ.comp_injective (fun _ _ h ↦ by omega)).sum_le_tsum _ fun _ _ ↦ (hη_pos _).le)
    exact mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2)
      (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hka_le : ‖a k‖ ^ 2 / 2 * η k ≤ 2 * (∑' m : ℕ, ‖a m‖ ^ 2) * η k := by
    have h1 : ‖a k‖ ^ 2 ≤ ∑' m : ℕ, ‖a m‖ ^ 2 := ha_l2.le_tsum k fun _ _ ↦ sq_nonneg _
    nlinarith [hη_pos k]
  calc ‖a k‖ ^ 2 / 2 * energyRemainder Ψ (M + 1) (f k) -
        2 * (∑' m : ℕ, ‖a m‖ ^ 2) * approxAdditivityEps η k
      = (‖a k‖ ^ 2 / 2 * energyRemainder Ψ (M + 1) (f k) -
          2 * (∑' m : ℕ, ‖a m‖ ^ 2) * η k) -
          2 * (∑' m : ℕ, ‖a m‖ ^ 2) * ((k : ℝ) * η k + ∑' j : ℕ, η (k + 1 + j)) := by
        rw [approxAdditivityEps_apply]; ring
    _ ≤ (‖a k‖ ^ 2 / 2 * energyRemainder Ψ (M + 1) (f k) - ‖a k‖ ^ 2 / 2 * η k) -
          ∑ ψ ∈ s, ‖stepPropagator ψ fLim - stepPropagator ψ (a k • f k)‖ ^ 2 :=
        sub_le_sub (sub_le_sub_left hka_le _) hrest_le
    _ ≤ (1 / 2 : ℝ) * ∑ ψ ∈ s, energyRemainder Ψ M (stepPropagator ψ (a k • f k)) -
          ∑ ψ ∈ s, ‖stepPropagator ψ fLim - stepPropagator ψ (a k • f k)‖ ^ 2 :=
        sub_le_sub_right hmain1 _
    _ ≤ ∑ ψ ∈ s, energyRemainder Ψ M (stepPropagator ψ fLim) := hsum_half

/-- Approximate super-additivity of the scattering energy remainder $W_N[\Psi]$ on nearly
frequency-separated signals (Lemma 2.1, technical bound). -/
theorem approx_additivity {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : ℕ → L2Signal d) (η : ℕ → ℝ) (hη_pos : ∀ k, 0 < η k)
    (hη_summ : Summable η) (a : ℕ → ℂ) (ha_l2 : Summable (fun k ↦ ‖a k‖ ^ 2))
    (Ψsub : ℕ → Set (FilterFun d))
    (hi : Summable (fun p : ℕ × ℕ ↦ ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖))
    (hii : Summable (approxAdditivityEps η))
    (hiii_sub : ∀ k, (Ψsub k).Finite ∧ Ψsub k ⊆ Ψ)
    (hiii_disj : Pairwise (fun j k ↦ Disjoint (Ψsub j) (Ψsub k)))
    (hiv : ∀ k, ∑' ψ : ↥(Ψ \ Ψsub k), ‖convL2 (f k) ψ.1‖ ^ 2 ≤ η k)
    (hv : ∀ k j, j < k → ∑' ψ : ↥(Ψsub k), ‖convL2 (f j) ψ.1‖ ^ 2 ≤ η k) :
    ∃ fLim : L2Signal d, HasSum (fun k : ℕ ↦ a k • f k) fLim ∧
      ‖fLim‖ ^ 2 ≤ ∑' p : ℕ × ℕ, ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖ ∧
      ∀ N ≥ 1, ∀ n : ℕ,
        Summable (fun k : ℕ ↦
          ‖a (n + k)‖ ^ 2 / 2 * energyRemainder Ψ N (f (n + k)) -
            2 * (∑' m : ℕ, ‖a m‖ ^ 2) * approxAdditivityEps η (n + k)) ∧
        (∑' k : ℕ,
          (‖a (n + k)‖ ^ 2 / 2 * energyRemainder Ψ N (f (n + k)) -
            2 * (∑' m : ℕ, ‖a m‖ ^ 2) * approxAdditivityEps η (n + k))) ≤
          energyRemainder Ψ N fLim := by
  classical
  obtain ⟨hsumm_series, hnorm_lim⟩ := summable_series_of_prod_inner f a hi
  let fLim : L2Signal d := ∑' k : ℕ, a k • f k
  have hfLim : HasSum (fun k : ℕ ↦ a k • f k) fLim := hsumm_series.hasSum
  refine ⟨fLim, hfLim, hnorm_lim, fun N hN n ↦ ?_⟩
  have hdiag : Summable (fun k : ℕ ↦ ‖a k‖ ^ 2 * ‖f k‖ ^ 2) := by
    refine (hi.comp_injective (i := fun k : ℕ ↦ (k, k))
      (fun _ _ h ↦ (Prod.mk.inj h).1)).congr fun k ↦ ?_
    have hinner : ‖⟪f k, f k⟫_ℂ‖ = ‖f k‖ ^ 2 := by simp
    rw [Function.comp_apply, hinner]; ring
  have hdiag_shift : Summable (fun k : ℕ ↦ ‖a (n + k)‖ ^ 2 * ‖f (n + k)‖ ^ 2) :=
    hdiag.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h)
  have hsumm_term1 : Summable (fun k : ℕ ↦
      ‖a (n + k)‖ ^ 2 / 2 * energyRemainder Ψ N (f (n + k))) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
      (energyRemainder_nonneg Ψ N _)) (fun k ↦ mul_le_mul (half_le_self (sq_nonneg _))
        (energyRemainder_le_norm_sq χ Ψ (Set.subset_insert χ Ψ) N (f (n + k)))
        (energyRemainder_nonneg Ψ N _) (sq_nonneg _)) hdiag_shift
  have hsumm_diff : Summable (fun k : ℕ ↦
      ‖a (n + k)‖ ^ 2 / 2 * energyRemainder Ψ N (f (n + k)) -
        2 * (∑' m : ℕ, ‖a m‖ ^ 2) * approxAdditivityEps η (n + k)) :=
    hsumm_term1.sub ((hii.comp_injective (i := fun k ↦ n + k)
      (fun _ _ h ↦ Nat.add_left_cancel h)).mul_left (2 * ∑' m : ℕ, ‖a m‖ ^ 2))
  refine ⟨hsumm_diff, ?_⟩
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine le_of_tendsto hsumm_diff.hasSum.tendsto_sum_nat (Eventually.of_forall fun K ↦ ?_)
  have hdisj_sum :
      (∑ k ∈ Finset.range K,
        ∑ ψ ∈ (hiii_sub (n + k)).1.toFinset, energyRemainder Ψ M (stepPropagator ψ fLim)) ≤
      energyRemainder Ψ (M + 1) fLim := by
    rw [energyRemainder_succ_cons χ Ψ (Set.subset_insert χ Ψ) M fLim]
    have hsumm_all : Summable (fun ψ : Ψ ↦ energyRemainder Ψ M (stepPropagator ψ.1 fLim)) :=
      Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ M _)
        (fun ψ ↦ (energyRemainder_le_norm_sq χ Ψ (Set.subset_insert χ Ψ) M _).trans_eq
          (by rw [stepPropagator_apply, norm_modulusL2]))
        ((summable_stepPropagator_norm_sq χ Ψ (Set.subset_insert χ Ψ) fLim).1.congr fun ψ ↦ by
          rw [stepPropagator_apply, norm_modulusL2])
    let S_K : Finset (FilterFun d) :=
      (Finset.range K).biUnion fun k ↦ (hiii_sub (n + k)).1.toFinset
    have hS_mem : ∀ ψ ∈ S_K, ψ ∈ Ψ := fun ψ hψ ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hψ
      exact (hiii_sub (n + k)).2 ((hiii_sub (n + k)).1.mem_toFinset.mp hk)
    have hbi_eq : (∑ k ∈ Finset.range K,
        ∑ ψ ∈ (hiii_sub (n + k)).1.toFinset, energyRemainder Ψ M (stepPropagator ψ fLim)) =
        ∑ ψ ∈ S_K, energyRemainder Ψ M (stepPropagator ψ fLim) :=
      (Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp (hiii_disj (by omega : n + k₁ ≠ n + k₂))
          ((hiii_sub (n + k₁)).1.mem_toFinset.mp h1)
          ((hiii_sub (n + k₂)).1.mem_toFinset.mp h2)).symm
    rw [hbi_eq]
    exact sum_finset_le_tsum_subtype hsumm_all (fun _ ↦ energyRemainder_nonneg Ψ M _) hS_mem
  exact (Finset.sum_le_sum fun k _ ↦ step_term_lower_bound χ Ψ f η hη_pos hη_summ a ha_l2 Ψsub
    hiii_sub hiii_disj hiv hv hfLim M (n + k)).trans hdisj_sum

/-- Simplified approximate super-additivity bound for the scattering energy remainder
$W_N[\Psi](f) \ge \delta \sum_{k=N}^\infty |a_k|^2$ under uniform lower remainder bounds and
geometric-tail tolerance control (Lemma 2.1, `Moreover`). -/
theorem approx_additivity_simplified {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : ℕ → L2Signal d) (η : ℕ → ℝ) (hη_pos : ∀ k, 0 < η k)
    (hη_summ : Summable η) (a : ℕ → ℂ) (ha_l2 : Summable (fun k ↦ ‖a k‖ ^ 2))
    (Ψsub : ℕ → Set (FilterFun d))
    (hi : Summable (fun p : ℕ × ℕ ↦ ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖))
    (hii : Summable (approxAdditivityEps η))
    (hiii_sub : ∀ k, (Ψsub k).Finite ∧ Ψsub k ⊆ Ψ)
    (hiii_disj : Pairwise (fun j k ↦ Disjoint (Ψsub j) (Ψsub k)))
    (hiv : ∀ k, ∑' ψ : ↥(Ψ \ Ψsub k), ‖convL2 (f k) ψ.1‖ ^ 2 ≤ η k)
    (hv : ∀ k j, j < k → ∑' ψ : ↥(Ψsub k), ‖convL2 (f j) ψ.1‖ ^ 2 ≤ η k)
    {δ : ℝ} (hδ : 0 < δ) (hvi : ∀ k ≥ 1, 4 * δ ≤ energyRemainder Ψ k (f k))
    (hvii : ∀ k ≥ 1,
      a k = 0 ∨ approxAdditivityEps η k ≤ δ * ‖a k‖ ^ 2 / (2 * ∑' m : ℕ, ‖a m‖ ^ 2)) :
    ∃ fLim : L2Signal d, HasSum (fun k : ℕ ↦ a k • f k) fLim ∧
      ‖fLim‖ ^ 2 ≤ ∑' p : ℕ × ℕ, ‖a p.1‖ * ‖a p.2‖ * ‖⟪f p.1, f p.2⟫_ℂ‖ ∧
      ∀ N ≥ 1, δ * (∑' k : ℕ, ‖a (N + k)‖ ^ 2) ≤ energyRemainder Ψ N fLim := by
  classical
  obtain ⟨fLim, hfLim, hnorm, _⟩ :=
    approx_additivity χ Ψ f η hη_pos hη_summ a ha_l2 Ψsub hi hii hiii_sub hiii_disj hiv hv
  refine ⟨fLim, hfLim, hnorm, fun N hN ↦ ?_⟩
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rcases eq_or_lt_of_le (tsum_nonneg fun m : ℕ ↦ sq_nonneg ‖a m‖) with hS0 | hSpos
  · have ha0 : ∀ m : ℕ, ‖a m‖ ^ 2 = 0 := fun m ↦ by
      have hle : ‖a m‖ ^ 2 ≤ ∑' j : ℕ, ‖a j‖ ^ 2 := ha_l2.le_tsum m fun _ _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖a m‖]
    simp [ha0, energyRemainder_nonneg]
  · rw [← tsum_mul_left]
    refine Real.tsum_le_of_sum_le (fun _ ↦ mul_nonneg hδ.le (sq_nonneg _)) fun s ↦ ?_
    let T : Finset ℕ := (s.image (fun j ↦ M + 1 + j)).filter (fun k ↦ a k ≠ 0)
    have hsum_eq :
        (∑ j ∈ s, δ * ‖a (M + 1 + j)‖ ^ 2) = ∑ k ∈ T, δ * ‖a k‖ ^ 2 := by
      have himg :
          (∑ j ∈ s, δ * ‖a (M + 1 + j)‖ ^ 2) =
            ∑ k ∈ s.image (fun j ↦ M + 1 + j), δ * ‖a k‖ ^ 2 :=
        (Finset.sum_image (f := fun k ↦ δ * ‖a k‖ ^ 2) (g := fun j ↦ M + 1 + j)
          (fun _ _ _ _ h ↦ Nat.add_left_cancel h)).symm
      dsimp only [T]
      rw [himg, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · simp [not_not.mp hk]
    have hterm_le : ∀ k ∈ T,
        δ * ‖a k‖ ^ 2 ≤
          ∑ ψ ∈ (hiii_sub k).1.toFinset, energyRemainder Ψ M (stepPropagator ψ fLim) := by
      intro k hk
      obtain ⟨hk_img, hka⟩ := Finset.mem_filter.mp hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk_img
      have hk1 : 1 ≤ M + 1 + j := by omega
      have hW : 4 * δ ≤ energyRemainder Ψ (M + 1) (f (M + 1 + j)) :=
        (hvi (M + 1 + j) hk1).trans
          (antitone_energyRemainder χ Ψ (f (M + 1 + j)) (Nat.le_add_right (M + 1) j))
      have hvii_k := (hvii (M + 1 + j) hk1).resolve_left hka
      have heps : 2 * (∑' m : ℕ, ‖a m‖ ^ 2) * approxAdditivityEps η (M + 1 + j) ≤
          δ * ‖a (M + 1 + j)‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hvii_k (mul_pos zero_lt_two hSpos).le
        rwa [mul_div_cancel₀ _ (mul_pos zero_lt_two hSpos).ne'] at h1
      have hstep := step_term_lower_bound χ Ψ f η hη_pos hη_summ a ha_l2 Ψsub hiii_sub
        hiii_disj hiv hv hfLim M (M + 1 + j)
      have hmid : δ * ‖a (M + 1 + j)‖ ^ 2 ≤
          ‖a (M + 1 + j)‖ ^ 2 / 2 * energyRemainder Ψ (M + 1) (f (M + 1 + j)) -
            2 * (∑' m : ℕ, ‖a m‖ ^ 2) * approxAdditivityEps η (M + 1 + j) := by
        nlinarith [sq_nonneg ‖a (M + 1 + j)‖]
      exact hmid.trans hstep
    have hsum_step :
        (∑ k ∈ T, ∑ ψ ∈ (hiii_sub k).1.toFinset, energyRemainder Ψ M (stepPropagator ψ fLim)) ≤
          energyRemainder Ψ (M + 1) fLim := by
      rw [energyRemainder_succ_cons χ Ψ (Set.subset_insert χ Ψ) M fLim]
      have hsumm_all : Summable (fun ψ : Ψ ↦ energyRemainder Ψ M (stepPropagator ψ.1 fLim)) :=
        Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ M _)
          (fun ψ ↦ (energyRemainder_le_norm_sq χ Ψ (Set.subset_insert χ Ψ) M _).trans_eq
            (by rw [stepPropagator_apply, norm_modulusL2]))
          ((summable_stepPropagator_norm_sq χ Ψ (Set.subset_insert χ Ψ) fLim).1.congr fun ψ ↦ by
            rw [stepPropagator_apply, norm_modulusL2])
      let S_T : Finset (FilterFun d) := T.biUnion fun k ↦ (hiii_sub k).1.toFinset
      have hS_mem : ∀ ψ ∈ S_T, ψ ∈ Ψ := fun ψ hψ ↦ by
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hψ
        exact (hiii_sub k).2 ((hiii_sub k).1.mem_toFinset.mp hk)
      have hbi_eq :
          (∑ k ∈ T, ∑ ψ ∈ (hiii_sub k).1.toFinset, energyRemainder Ψ M (stepPropagator ψ fLim)) =
            ∑ ψ ∈ S_T, energyRemainder Ψ M (stepPropagator ψ fLim) :=
        (Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          Set.disjoint_left.mp (hiii_disj hne) ((hiii_sub k₁).1.mem_toFinset.mp h1)
            ((hiii_sub k₂).1.mem_toFinset.mp h2)).symm
      rw [hbi_eq]
      exact sum_finset_le_tsum_subtype hsumm_all (fun _ ↦ energyRemainder_nonneg Ψ M _) hS_mem
    rw [hsum_eq]
    exact (Finset.sum_le_sum hterm_le).trans hsum_step

/-! ### Arbitrarily Slow Energy Remainder Construction (Theorem 2.2) -/

private lemma exists_nat_strict_drop {E : ℕ → ℝ} (hE : IsPosAntitoneNullSeq E) (n : ℕ) :
    ∃ k ≥ n, 1 ≤ k ∧ E (k + 1) < E k := by
  obtain ⟨hE_pos, hE_anti, hE_tend⟩ := isPosAntitoneNullSeq_iff.mp hE
  by_contra hno; push Not at hno
  let K := max n 1
  have hconst : ∀ m : ℕ, E (K + m) = E K := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : 1 ≤ K + m := le_trans (le_max_right n 1) (Nat.le_add_right K m)
      have hle1 := hno (K + m) (le_trans (le_max_left n 1) (Nat.le_add_right K m)) h1
      have hle2 := hE_anti (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr (Nat.le_succ_of_le h1))
        (Nat.le_succ (K + m))
      rw [← add_assoc, le_antisymm hle2 hle1, ih]
  exact (hE_pos K (le_max_right n 1)).ne' (tendsto_nhds_unique tendsto_const_nhds
    ((hE_tend.comp ((tendsto_add_atTop_nat K).congr fun m ↦ add_comm m K)).congr
      fun m ↦ hconst m))

private def nextStrictDrop (E : ℕ → ℝ) (hE : IsPosAntitoneNullSeq E) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.find (exists_nat_strict_drop hE (nextStrictDrop E hE r + 1))

private lemma strictMono_nextStrictDrop {E : ℕ → ℝ} (hE : IsPosAntitoneNullSeq E) :
    StrictMono (nextStrictDrop E hE) :=
  strictMono_nat_of_lt_succ fun r ↦
    (Nat.find_spec (exists_nat_strict_drop hE (nextStrictDrop E hE r + 1))).1

private lemma nextStrictDrop_spec {E : ℕ → ℝ} (hE : IsPosAntitoneNullSeq E) {r : ℕ}
    (hr : 1 ≤ r) :
    1 ≤ nextStrictDrop E hE r ∧ E (nextStrictDrop E hE r + 1) < E (nextStrictDrop E hE r) := by
  rcases r with _ | r
  · omega
  · exact (Nat.find_spec (exists_nat_strict_drop hE (nextStrictDrop E hE r + 1))).2

private lemma eq_nextStrictDrop_of_strict_drop {E : ℕ → ℝ} (hE : IsPosAntitoneNullSeq E)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : E (k + 1) < E k) :
    ∃ r : ℕ, 1 ≤ r ∧ nextStrictDrop E hE r = k := by
  have hgt : ∃ r : ℕ, k < nextStrictDrop E hE r :=
    ⟨k + 1, Nat.lt_of_succ_le ((strictMono_nextStrictDrop hE).id_le (k + 1))⟩
  have hR_gt : k < nextStrictDrop E hE (Nat.find hgt) := Nat.find_spec hgt
  rcases hR : Nat.find hgt with _ | r
  · simp [hR, nextStrictDrop] at hR_gt
  · rw [hR] at hR_gt
    have hle : nextStrictDrop E hE r ≤ k := by
      by_contra hlt; exact Nat.find_min hgt (show r < Nat.find hgt by omega) (not_le.mp hlt)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hr1 : 1 ≤ r := by
        by_contra hr0; have hr_eq : r = 0 := by omega
        subst hr_eq; simp [nextStrictDrop] at hk1
      exact ⟨r, hr1, rfl⟩
    · exact (Nat.find_min (exists_nat_strict_drop hE (nextStrictDrop E hE r + 1)) hR_gt
        ⟨hlt, hk1, hk2⟩).elim

private lemma sum_Ico_sub_eq (E : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (E k - E (k + 1)) = E a - E b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]; ring

private lemma prod_inner_bound_of_tol {d : ℕ} (g : ℕ → L2Signal d) (b : ℕ → ℂ)
    (hb : Summable (fun k : ℕ ↦ ‖b k‖ ^ 2)) (η : ℕ → ℝ) (hη_pos : ∀ k, 0 < η k)
    (CF : ℝ) (hCF_pos : 0 < CF) (hg_bdd : ∀ k, ‖g k‖ ^ 2 ≤ CF)
    (hg_orth : ∀ j k, j < k → ‖⟪g k, g j⟫_ℂ‖ ≤ η k)
    (hη_cs : Summable (fun k : ℕ ↦ (k : ℝ) * η k ^ 2) ∧
      (∑' k : ℕ, (k : ℝ) * η k ^ 2) ≤ CF ^ 2 / 4) :
    Summable (fun p : ℕ × ℕ ↦ ‖b p.1‖ * ‖b p.2‖ * ‖⟪g p.1, g p.2⟫_ℂ‖) ∧
      ∑' p : ℕ × ℕ, ‖b p.1‖ * ‖b p.2‖ * ‖⟪g p.1, g p.2⟫_ℂ‖ ≤
        2 * CF * (∑' k : ℕ, ‖b k‖ ^ 2) := by
  let term : ℕ × ℕ → ℝ := fun p ↦ ‖b p.1‖ * ‖b p.2‖ * ‖⟪g p.1, g p.2⟫_ℂ‖
  let S_b := ∑' k : ℕ, ‖b k‖ ^ 2
  have hS_b_nn : 0 ≤ S_b := tsum_nonneg fun _ ↦ sq_nonneg _
  have hrange_bound : ∀ M : ℕ, ∑ p ∈ Finset.range M ×ˢ Finset.range M, term p ≤ 2 * CF * S_b := by
    intro M
    rw [Finset.sum_product' (f := fun k j ↦ term (k, j))]
    have hsplit : ∀ k ∈ Finset.range M,
        (∑ j ∈ Finset.range M, term (k, j)) =
          term (k, k) + (∑ j ∈ Finset.range k, term (k, j)) +
            ∑ j ∈ Finset.Ico (k + 1) M, term (k, j) := fun k hk ↦ by
      have hkM : k < M := Finset.mem_range.mp hk
      have hdecomp : Finset.range M = insert k (Finset.range k ∪ Finset.Ico (k + 1) M) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hk_not : k ∉ Finset.range k ∪ Finset.Ico (k + 1) M := by
        simp [Finset.mem_range, Finset.mem_Ico]
      have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) M) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hdecomp, Finset.sum_insert hk_not, Finset.sum_union hdisj]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdiag : (∑ k ∈ Finset.range M, term (k, k)) ≤ CF * S_b := by
      calc ∑ k ∈ Finset.range M, term (k, k)
          = ∑ k ∈ Finset.range M, ‖b k‖ ^ 2 * ‖g k‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hinner : ‖⟪g k, g k⟫_ℂ‖ = ‖g k‖ ^ 2 := by simp
              dsimp only [term]; rw [hinner]; ring
        _ ≤ ∑ k ∈ Finset.range M, CF * ‖b k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [mul_comm (‖b k‖ ^ 2)]; exact mul_le_mul_of_nonneg_right (hg_bdd k) (sq_nonneg _)
        _ = CF * ∑ k ∈ Finset.range M, ‖b k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ CF * S_b := mul_le_mul_of_nonneg_left
            (hb.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _) hCF_pos.le
    have hsymm_eq :
        (∑ k ∈ Finset.range M, ∑ j ∈ Finset.Ico (k + 1) M, term (k, j)) =
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range j, term (j, k) := by
      have h1 : ∀ k ∈ Finset.range M,
          (∑ j ∈ Finset.Ico (k + 1) M, term (k, j)) =
            ∑ j ∈ Finset.range M, if k < j then term (j, k) else 0 := fun k _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj
          simp [Finset.mem_filter, Finset.mem_range, hj.2, Nat.lt_of_succ_le hj.1]
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨j, Finset.mem_Ico.mpr ⟨hj.2, hj.1⟩, rfl⟩
        · intro j _; dsimp only [term]; rw [mul_comm ‖b k‖ ‖b j‖, norm_inner_symm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter]
      have hfil : (Finset.range M).filter (fun k ↦ k < j) = Finset.range j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun hk ↦ ⟨hk.trans (Finset.mem_range.mp hj), hk⟩⟩
      exact Finset.sum_congr hfil fun _ _ ↦ rfl
    have hlow : (∑ k ∈ Finset.range M, ∑ j ∈ Finset.range k, term (k, j)) ≤ CF / 2 * S_b := by
      have hrow : ∀ k ∈ Finset.range M,
          (∑ j ∈ Finset.range k, term (k, j)) ≤ ‖b k‖ * (Real.sqrt k * η k) * Real.sqrt S_b := by
        intro k _
        have hcs : (∑ j ∈ Finset.range k, 1 * ‖b j‖) ≤ Real.sqrt k * Real.sqrt S_b := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ))
            (fun j ↦ ‖b j‖)
          rw [show (∑ _j ∈ Finset.range k, (1 : ℝ) ^ 2) = k by simp] at hsq
          exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp <| by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt hS_b_nn]
            exact hsq.trans (mul_le_mul_of_nonneg_left
              (hb.sum_le_tsum (Finset.range k) fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg k))
        calc ∑ j ∈ Finset.range k, term (k, j)
            ≤ ∑ j ∈ Finset.range k, (‖b k‖ * η k) * (1 * ‖b j‖) :=
              Finset.sum_le_sum fun j hj ↦ by
                have h2 := mul_le_mul_of_nonneg_left (hg_orth j k (Finset.mem_range.mp hj))
                  (mul_nonneg (norm_nonneg (b k)) (norm_nonneg (b j)))
                dsimp only [term]; linarith
          _ = (‖b k‖ * η k) * ∑ j ∈ Finset.range k, 1 * ‖b j‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ (‖b k‖ * η k) * (Real.sqrt k * Real.sqrt S_b) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg (norm_nonneg _) (hη_pos k).le)
          _ = ‖b k‖ * (Real.sqrt k * η k) * Real.sqrt S_b := by ring
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [← Finset.sum_mul]
      have hcs_outer : (∑ k ∈ Finset.range M, ‖b k‖ * (Real.sqrt k * η k)) ≤
          Real.sqrt S_b * (CF / 2) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun k : ℕ ↦ ‖b k‖)
          (fun k : ℕ ↦ Real.sqrt k * η k)
        have h2 : (∑ k ∈ Finset.range M, (Real.sqrt k * η k) ^ 2) ≤ CF ^ 2 / 4 := by
          have heq : (fun k : ℕ ↦ (Real.sqrt k * η k) ^ 2) = fun k : ℕ ↦ (k : ℝ) * η k ^ 2 :=
            funext fun k ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          rw [heq]
          exact (hη_cs.1.sum_le_tsum (Finset.range M) fun _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).trans hη_cs.2
        exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hη_pos _).le))
          (by positivity)).mp <| by
            rw [mul_pow, Real.sq_sqrt hS_b_nn, show (CF / 2) ^ 2 = CF ^ 2 / 4 by ring]
            exact hsq.trans (mul_le_mul
              (hb.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _) h2
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS_b_nn)
      calc (∑ k ∈ Finset.range M, ‖b k‖ * (Real.sqrt k * η k)) * Real.sqrt S_b
          ≤ (Real.sqrt S_b * (CF / 2)) * Real.sqrt S_b :=
            mul_le_mul_of_nonneg_right hcs_outer (Real.sqrt_nonneg S_b)
        _ = (CF / 2) * S_b := by
            rw [mul_assoc, mul_comm (CF / 2), ← mul_assoc, Real.mul_self_sqrt hS_b_nn]; ring
    rw [hsymm_eq]; linarith
  have hfin_bound : ∀ s : Finset (ℕ × ℕ), ∑ p ∈ s, term p ≤ 2 * CF * S_b := fun s ↦ by
    let M := (s.image Prod.fst ∪ s.image Prod.snd).sup id + 1
    have hM : s ⊆ Finset.range M ×ˢ Finset.range M := fun ⟨k, j⟩ hkj ↦ by
      have hk_le : k ≤ (s.image Prod.fst ∪ s.image Prod.snd).sup id := Finset.le_sup (f := id)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hkj))
      have hj_le : j ≤ (s.image Prod.fst ∪ s.image Prod.snd).sup id := Finset.le_sup (f := id)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hkj))
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ by positivity).trans
      (hrange_bound M)
  exact ⟨summable_of_sum_le (fun _ ↦ by positivity) hfin_bound,
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin_bound⟩

private lemma exists_tol_for_slow_prop (t : ℕ → ℝ) (ht_pos : ∀ k, 0 < t k)
    (CF : ℝ) (hCF_pos : 0 < CF) (ht_le : ∀ k, t k ≤ CF / 2) :
    ∃ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ Summable η ∧ Summable (approxAdditivityEps η) ∧
      (∀ k, approxAdditivityEps η k ≤ t k) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * η k ^ 2) ∧
      (∑' k : ℕ, (k : ℝ) * η k ^ 2) ≤ CF ^ 2 / 4 := by
  let m_min : ℕ → ℝ := fun k ↦ (Finset.range (k + 1)).inf' ⟨k, Finset.self_mem_range_succ k⟩ t
  have hm_pos : ∀ k, 0 < m_min k := fun k ↦ (Finset.lt_inf'_iff _).mpr fun i _ ↦ ht_pos i
  have hm_anti : Antitone m_min := fun j k hjk ↦
    Finset.inf'_mono t (Finset.range_mono (Nat.succ_le_succ hjk)) _
  have hm_le_t : ∀ k, m_min k ≤ t k := fun k ↦ Finset.inf'_le t (Finset.self_mem_range_succ k)
  let η : ℕ → ℝ := fun k ↦ m_min k / (((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1))
  have hη_pos : ∀ k, 0 < η k := fun k ↦ div_pos (hm_pos k) (mul_pos (by positivity) (by positivity))
  have hη_le_CF : ∀ k, η k ≤ (CF / 2) / (2 : ℝ) ^ (k + 1) := fun k ↦ by
    have h2 : (2 : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [pow_pos (zero_lt_two (α := ℝ)) (k + 1)]
    exact div_le_div₀ (by positivity) ((hm_le_t k).trans (ht_le k)) (by positivity) h2
  have hη_summ : Summable η := by
    have hgeom : Summable (fun k : ℕ ↦ (CF / 2) * ((1 / 2 : ℝ) ^ (k + 1))) :=
      (summable_geometric_two.comp_injective Nat.succ_injective).mul_left (CF / 2)
    refine Summable.of_nonneg_of_le (fun k ↦ (hη_pos k).le) (fun k ↦ ?_) hgeom
    exact (hη_le_CF k).trans_eq (by simp [div_eq_mul_inv, inv_pow])
  have hη_tail_le : ∀ k : ℕ, ∑' j : ℕ, η (k + 1 + j) ≤ η k := fun k ↦ by
    have hterm : ∀ j : ℕ, η (k + 1 + j) ≤ η k * (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
      have hden_le : ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1) ≤
          (((k + 1 + j : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (k + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (k : ℝ) ≤ ((k + 1 + j : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1 + j)
        linarith
      have hpow : (2 : ℝ) ^ (k + 1 + j + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (j + 1) := by
        rw [show k + 1 + j + 1 = (k + 1) + (j + 1) by omega, pow_add]
      have h_eq : η (k + 1 + j) =
          (m_min (k + 1 + j) / ((((k + 1 + j : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (k + 1))) *
            (1 / 2 : ℝ) ^ (j + 1) := by
        dsimp only [η]; rw [hpow, one_div_pow]; field_simp
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ (hm_pos _).le (hm_anti (by omega)) (by positivity) hden_le) (by positivity)
    have htsum_geom : (∑' j : ℕ, η k * (1 / 2 : ℝ) ^ (j + 1)) = η k := by
      rw [tsum_mul_left]
      have hhalf : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 := by
        simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_two]; norm_num
      rw [hhalf, mul_one]
    exact ((hη_summ.comp_injective (fun _ _ h ↦ by omega)).tsum_le_tsum hterm
      ((summable_geometric_two.comp_injective Nat.succ_injective).mul_left (η k))).trans_eq
      htsum_geom
  have heps_le : ∀ k : ℕ, approxAdditivityEps η k ≤ m_min k / (2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [approxAdditivityEps_apply]
    calc ((k : ℝ) + 1) * η k + ∑' j : ℕ, η (k + 1 + j)
        ≤ ((k : ℝ) + 1) * η k + η k := by linarith [hη_tail_le k]
      _ = ((k : ℝ) + 2) * (m_min k / (((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1))) := by ring
      _ = m_min k / (2 : ℝ) ^ (k + 1) := by
          have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp
  have heps_summ : Summable (approxAdditivityEps η) := by
    have hgeom : Summable (fun k : ℕ ↦ (CF / 2) * ((1 / 2 : ℝ) ^ (k + 1))) :=
      (summable_geometric_two.comp_injective Nat.succ_injective).mul_left (CF / 2)
    refine Summable.of_nonneg_of_le (fun k ↦ by
      rw [approxAdditivityEps_apply]
      exact add_nonneg (mul_nonneg (by positivity) (hη_pos k).le)
        (tsum_nonneg fun j ↦ (hη_pos _).le)) (fun k ↦ (heps_le k).trans (by
      have h1 := div_le_div_of_nonneg_right ((hm_le_t k).trans (ht_le k))
        (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1))
      simpa [div_eq_mul_inv, inv_pow] using h1)) hgeom
  have heps_le_t : ∀ k, approxAdditivityEps η k ≤ t k := fun k ↦
    (heps_le k).trans ((div_le_self (hm_pos k).le (by
      have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith)).trans (hm_le_t k))
  have hη_cs : Summable (fun k : ℕ ↦ (k : ℝ) * η k ^ 2) ∧
      (∑' k : ℕ, (k : ℝ) * η k ^ 2) ≤ CF ^ 2 / 4 := by
    have hbound : ∀ k : ℕ, (k : ℝ) * η k ^ 2 ≤ (CF ^ 2 / 16) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      have hη_sq := pow_le_pow_left₀ (hη_pos k).le (hη_le_CF k) 2
      have hpow_calc : (2 : ℝ) ^ k * ((CF / 2) / (2 : ℝ) ^ (k + 1)) ^ 2 =
          (CF ^ 2 / 16) * (1 / 2 : ℝ) ^ k := by
        have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
        have hcancel : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
          rw [← mul_pow, one_div_mul_cancel two_ne_zero, one_pow]
        rw [div_pow, hpow2]; field_simp
        nlinarith [hcancel]
      exact (mul_le_mul hk_le hη_sq (sq_nonneg _) (by positivity)).trans_eq hpow_calc
    have hgeom : Summable (fun k : ℕ ↦ (CF ^ 2 / 16) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left _
    have hsumm := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hgeom
    refine ⟨hsumm, (hsumm.tsum_le_tsum hbound hgeom).trans ?_⟩
    rw [tsum_mul_left, tsum_geometric_two]; nlinarith [sq_nonneg CF]
  exact ⟨η, hη_pos, hη_summ, heps_summ, heps_le_t, hη_cs.1, hη_cs.2⟩

/-- Existence of signals with arbitrarily slow energy decay rate $W_N[\Psi](f_E) \ge \delta E_N$
for any nonincreasing positive null-sequence $E$ whenever $F = (f_m)$ satisfies boundedness,
approximate orthogonality, frequency separation, and uniform depth-$k$ energy remainder lower bounds
(Theorem 2.2). -/
theorem arbitrarily_slow_energyRemainder {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (F : ℕ → L2Signal d)
    (h_bdd : BddAbove (Set.range fun m : ℕ ↦ ‖F m‖ ^ 2)) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ η : ℕ → ℝ, (∀ k, 0 < η k) →
      ∃ (Ψsub : ℕ → Set (FilterFun d)) (m : ℕ → ℕ),
        m 0 = 0 ∧ StrictMono m ∧
        (∀ j k, j < k → ‖⟪F (m k), F (m j)⟫_ℂ‖ ≤ η k) ∧
        (∀ k, (Ψsub k).Finite ∧ Ψsub k ⊆ Ψ) ∧
        Pairwise (fun j k ↦ Disjoint (Ψsub j) (Ψsub k)) ∧
        (∀ k, ∑' ψ : ↥(Ψ \ Ψsub k), ‖convL2 (F (m k)) ψ.1‖ ^ 2 ≤ η k) ∧
        (∀ k j, j < k → ∑' ψ : ↥(Ψsub k), ‖convL2 (F (m j)) ψ.1‖ ^ 2 ≤ η k) ∧
        ∀ k ≥ 1, 4 * δ ≤ energyRemainder Ψ k (F (m k)))
    (E : ℕ → ℝ) (hE : IsPosAntitoneNullSeq E) :
    let CF : ℝ := sSup (Set.range fun m : ℕ ↦ ‖F m‖ ^ 2)
    ∃ fE : L2Signal d,
      ‖fE‖ ^ 2 ≤ 2 * CF * (1 + E 1) ∧
      ‖fE - F 0‖ ^ 2 ≤ 2 * CF * E 1 ∧
      ∀ N ≥ 1, δ * E N ≤ energyRemainder Ψ N fE := by
  classical
  dsimp only
  obtain ⟨hE_pos, hE_anti, hE_tend⟩ := isPosAntitoneNullSeq_iff.mp hE
  set CF : ℝ := sSup (Set.range fun m : ℕ ↦ ‖F m‖ ^ 2)
  have hCF_le : ∀ n : ℕ, ‖F n‖ ^ 2 ≤ CF := fun n ↦ le_csSup h_bdd (Set.mem_range_self n)
  have hCF_pos : 0 < CF := by
    obtain ⟨_, m₀, _, _, _, _, _, _, _, hW⟩ := hsep (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    calc 0 < 4 * δ := by positivity
      _ ≤ energyRemainder Ψ 1 (F (m₀ 1)) := hW 1 le_rfl
      _ ≤ ‖F (m₀ 1)‖ ^ 2 := energyRemainder_le_norm_sq χ Ψ (Set.subset_insert χ Ψ) 1 _
      _ ≤ CF := hCF_le (m₀ 1)
  let ι : ℕ → ℕ := nextStrictDrop E hE
  have hι_strict : StrictMono ι := strictMono_nextStrictDrop hE
  let b : ℕ → ℂ := fun r ↦
    if r = 0 then 1 else ((Real.sqrt (E (ι r) - E (ι r + 1)) : ℝ) : ℂ)
  have hb_sq : ∀ r ≥ 1, ‖b r‖ ^ 2 = E (ι r) - E (ι r + 1) := fun r hr ↦ by
    have hnn : 0 ≤ E (ι r) - E (ι r + 1) := sub_nonneg.mpr (nextStrictDrop_spec hE hr).2.le
    simp only [b, Nat.ne_of_gt hr, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Real.sq_sqrt hnn]
  have hb_tail_hasSum : ∀ N ≥ 1, ∀ R ≥ 1, (∀ r : ℕ, R ≤ r ↔ N ≤ ι r) →
      HasSum (fun r : ℕ ↦ ‖b (R + r)‖ ^ 2) (E N) := fun N hN R hR hiff ↦ by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
    have hpart : ∀ M : ℕ, ∑ r ∈ Finset.range M, ‖b (R + r)‖ ^ 2 = E N - E (ι (R + M)) := fun M ↦ by
      rw [← sum_Ico_sub_eq E ((hiff (R + M)).mp (Nat.le_add_right R M))]
      have hbij : (∑ r ∈ Finset.range M, ‖b (R + r)‖ ^ 2) =
          ∑ k ∈ Finset.Ico N (ι (R + M)),
            if 1 ≤ k ∧ E (k + 1) < E k then E k - E (k + 1) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ ↦ ι (R + r)) ?_
          (fun _ _ _ _ heq ↦ by have := hι_strict.injective heq; omega) ?_
          (fun r _ ↦ hb_sq (R + r) (by omega))
        · intro r hr; rw [Finset.mem_range] at hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(hiff (R + r)).mp (by omega),
            hι_strict (by omega)⟩, nextStrictDrop_spec hE (by omega)⟩
        · intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk
          obtain ⟨q, _, hq⟩ := eq_nextStrictDrop_of_strict_drop hE hk.2.1 hk.2.2
          have hqR : R ≤ q := (hiff q).mpr (by rw [show ι q = k from hq]; exact hk.1.1)
          have hqM : q < R + M :=
            hι_strict.lt_iff_lt.mp (by rw [show ι q = k from hq]; exact hk.1.2)
          exact ⟨q - R, Finset.mem_range.mpr (by omega), by
            simp only [show R + (q - R) = q by omega]; exact hq⟩
      rw [hbij]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs with hkS
      · rfl
      · have hk1 : 1 ≤ k := hN.trans (Finset.mem_Ico.mp hk).1
        have hle := hE_anti (Set.mem_Ici.mpr hk1) (Set.mem_Ici.mpr (Nat.le_succ_of_le hk1))
          (Nat.le_succ k)
        have hnotlt : ¬ E (k + 1) < E k := fun hlt ↦ hkS ⟨hk1, hlt⟩
        linarith
    have htend_ι := hι_strict.tendsto_atTop.comp
      ((tendsto_add_atTop_nat R).congr fun m ↦ add_comm m R)
    have htend_sub := (tendsto_const_nhds (x := E N)).sub (hE_tend.comp htend_ι)
    rw [sub_zero] at htend_sub
    exact htend_sub.congr fun M ↦ (hpart M).symm
  have hb_tail_1 : HasSum (fun r : ℕ ↦ ‖b (1 + r)‖ ^ 2) (E 1) :=
    hb_tail_hasSum 1 le_rfl 1 le_rfl fun r ↦ ⟨fun hr ↦
      le_trans (nextStrictDrop_spec hE le_rfl).1 (hι_strict.monotone hr), fun hι ↦ by
      by_contra hr0; have hr : r = 0 := by omega
      subst hr; simp [ι, nextStrictDrop] at hι⟩
  have ha_l2_hasSum : HasSum (fun r : ℕ ↦ ‖b r‖ ^ 2) (1 + E 1) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _), ← tendsto_add_atTop_iff_nat 1]
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) (E 1)).mp hb_tail_1)
    refine ht.congr fun M ↦ ?_
    rw [Finset.sum_range_succ', show ‖b 0‖ ^ 2 = 1 by simp [b], add_comm]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k 1]
  have hb_l2 : Summable (fun r : ℕ ↦ ‖b r‖ ^ 2) := ha_l2_hasSum.summable
  have hS_b : ∑' r : ℕ, ‖b r‖ ^ 2 = 1 + E 1 := ha_l2_hasSum.tsum_eq
  let t : ℕ → ℝ := fun k ↦
    if k = 0 then CF / 2 else min (δ * ‖b k‖ ^ 2 / (2 * (1 + E 1))) (CF / 2)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by
    rcases k with _ | k
    · simpa [t] using half_pos hCF_pos
    · have hbpos : 0 < ‖b (k + 1)‖ ^ 2 := by
        rw [hb_sq (k + 1) (by omega)]; exact sub_pos.mpr (nextStrictDrop_spec hE (by omega)).2
      have hE1 : 0 < 1 + E 1 := by linarith [hE_pos 1 le_rfl]
      simp only [t, Nat.succ_ne_zero, ↓reduceIte, lt_min_iff]
      exact ⟨div_pos (mul_pos hδ hbpos) (mul_pos zero_lt_two hE1), half_pos hCF_pos⟩
  have ht_le_CF : ∀ k, t k ≤ CF / 2 := fun k ↦ by
    rcases k with _ | k
    · simp [t]
    · simp only [t, Nat.succ_ne_zero, ↓reduceIte, min_le_iff, le_rfl, or_true]
  obtain ⟨η, hη_pos, hη_summ, heps_summ, heps_le_t, hη_cs_sum, hη_cs_le⟩ :=
    exists_tol_for_slow_prop t ht_pos CF hCF_pos ht_le_CF
  have hvii : ∀ k ≥ 1, approxAdditivityEps η k ≤ δ * ‖b k‖ ^ 2 / (2 * ∑' m : ℕ, ‖b m‖ ^ 2) :=
    fun k hk ↦ by rw [hS_b]; exact (heps_le_t k).trans (by simp [t, Nat.ne_of_gt hk])
  let η' : ℕ → ℝ := fun k ↦ if h : ∃ r : ℕ, ι r = k then η h.choose else 1
  have hη'_pos : ∀ k, 0 < η' k := fun k ↦ by
    dsimp only [η']; split_ifs
    · exact hη_pos _
    · exact zero_lt_one
  have hη'_ι : ∀ r : ℕ, η' (ι r) = η r := fun r ↦ by
    dsimp only [η']; split_ifs with hex
    · rw [hι_strict.injective hex.choose_spec]
    · exact (hex ⟨r, rfl⟩).elim
  obtain ⟨Ψsub', m', hm'0, hm'strict, hm'orth, hm'sub, hm'disj, hm'iv, hm'v, hm'vi⟩ :=
    hsep η' hη'_pos
  let g : ℕ → L2Signal d := fun r ↦ F (m' (ι r))
  let Ψsub_g : ℕ → Set (FilterFun d) := fun r ↦ Ψsub' (ι r)
  obtain ⟨hi_main, hi_bound_0⟩ :=
    prod_inner_bound_of_tol g b hb_l2 η hη_pos CF hCF_pos (fun r ↦ hCF_le (m' (ι r)))
      (fun j k hjk ↦ by simpa only [hη'_ι k] using hm'orth (ι j) (ι k) (hι_strict hjk))
      ⟨hη_cs_sum, hη_cs_le⟩
  obtain ⟨fE, hfE_hasSum, hfE_norm_raw, hfE_tech⟩ :=
    approx_additivity χ Ψ g η hη_pos hη_summ b hb_l2 Ψsub_g hi_main heps_summ
      (fun r ↦ hm'sub (ι r)) (fun j k hjk ↦ hm'disj (hι_strict.injective.ne hjk))
      (fun r ↦ by simpa only [hη'_ι r] using hm'iv (ι r))
      (fun r j hjr ↦ by simpa only [hη'_ι r] using hm'v (ι r) (ι j) (hι_strict hjr))
  have hfE_norm : ‖fE‖ ^ 2 ≤ 2 * CF * (1 + E 1) := hfE_norm_raw.trans (hS_b ▸ hi_bound_0)
  have hfE_diff_norm : ‖fE - F 0‖ ^ 2 ≤ 2 * CF * E 1 := by
    let g1 : ℕ → L2Signal d := fun r ↦ g (r + 1)
    let b1 : ℕ → ℂ := fun r ↦ b (r + 1)
    let η1 : ℕ → ℝ := fun r ↦ η (r + 1)
    have hη1_cs : Summable (fun r : ℕ ↦ (r : ℝ) * η1 r ^ 2) ∧
        (∑' r : ℕ, (r : ℝ) * η1 r ^ 2) ≤ CF ^ 2 / 4 := by
      have hle_shift : ∀ r : ℕ, (r : ℝ) * η (r + 1) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) * η (r + 1) ^ 2 :=
        fun r ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (sq_nonneg _)
      have hsumm_shift : Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * η (r + 1) ^ 2) :=
        hη_cs_sum.comp_injective (fun _ _ h ↦ by omega)
      have hsumm1 := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_shift hsumm_shift
      have htsum_le : (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * η (r + 1) ^ 2) ≤
          ∑' r : ℕ, (r : ℝ) * η r ^ 2 := by rw [hη_cs_sum.tsum_eq_zero_add]; simp
      exact ⟨hsumm1, (hsumm1.tsum_le_tsum hle_shift hsumm_shift).trans (htsum_le.trans hη_cs_le)⟩
    obtain ⟨hi_1, hi_bound_1⟩ := prod_inner_bound_of_tol g1 b1
      (hb_l2.comp_injective (fun _ _ h ↦ by omega)) η1 (fun r ↦ hη_pos (r + 1)) CF hCF_pos
      (fun r ↦ hCF_le (m' (ι (r + 1)))) (fun j k hjk ↦ by
        simpa only [hη'_ι (k + 1)] using hm'orth (ι (j + 1)) (ι (k + 1)) (hι_strict (by omega)))
      hη1_cs
    have hsub_hasSum : HasSum (fun r : ℕ ↦ b1 r • g1 r) (fE - F 0) := by
      have hg0 : b 0 • g 0 = F 0 := by simp [b, g, ι, nextStrictDrop, hm'0]
      have hsub1 := (hasSum_nat_add_iff' 1).mpr hfE_hasSum
      rw [Finset.sum_range_one, hg0] at hsub1
      exact hsub1.congr_fun fun r ↦ by simp [b1, g1]
    obtain ⟨hsumm1, hnorm1⟩ := summable_series_of_prod_inner g1 b1 hi_1
    rw [hsub_hasSum.unique hsumm1.hasSum]
    exact hnorm1.trans (hi_bound_1.trans (by
      rw [show (∑' r : ℕ, ‖b1 r‖ ^ 2) = E 1 by simpa [b1, add_comm] using hb_tail_1.tsum_eq]))
  have hfE_rem : ∀ N ≥ 1, δ * E N ≤ energyRemainder Ψ N fE := fun N hN ↦ by
    have hex_r : ∃ r : ℕ, 1 ≤ r ∧ N ≤ ι r := ⟨N, hN, hι_strict.id_le N⟩
    let R := Nat.find hex_r
    have hR_spec := Nat.find_spec hex_r
    have hR_iff : ∀ r : ℕ, R ≤ r ↔ N ≤ ι r := fun r ↦
      ⟨fun hRr ↦ hR_spec.2.trans (hι_strict.monotone hRr), fun hNr ↦ Nat.find_min' hex_r ⟨by
        by_contra hr0; have hr_eq : r = 0 := by omega
        subst hr_eq; simp [ι, nextStrictDrop] at hNr; omega, hNr⟩⟩
    have htail_N := hb_tail_hasSum N hN R hR_spec.1 hR_iff
    obtain ⟨hsumm_rhs, hle_rem⟩ := hfE_tech N hN R
    have hterm : ∀ k : ℕ, δ * ‖b (R + k)‖ ^ 2 ≤
        ‖b (R + k)‖ ^ 2 / 2 * energyRemainder Ψ N (g (R + k)) -
          2 * (∑' m : ℕ, ‖b m‖ ^ 2) * approxAdditivityEps η (R + k) := fun k ↦ by
      have hNι : N ≤ ι (R + k) := (hR_iff (R + k)).mp (Nat.le_add_right R k)
      have hW_ge : 4 * δ ≤ energyRemainder Ψ N (g (R + k)) :=
        (hm'vi (ι (R + k)) (hN.trans hNι)).trans (antitone_energyRemainder χ Ψ (g (R + k)) hNι)
      have hSpos : 0 < ∑' m : ℕ, ‖b m‖ ^ 2 := by rw [hS_b]; linarith [hE_pos 1 le_rfl]
      have heps : 2 * (∑' m : ℕ, ‖b m‖ ^ 2) * approxAdditivityEps η (R + k) ≤
          δ * ‖b (R + k)‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hvii (R + k) (by omega))
          (mul_pos zero_lt_two hSpos).le
        rwa [mul_div_cancel₀ _ (mul_pos zero_lt_two hSpos).ne'] at h1
      nlinarith [sq_nonneg ‖b (R + k)‖]
    calc δ * E N
        = δ * ∑' k : ℕ, ‖b (R + k)‖ ^ 2 := by rw [htail_N.tsum_eq]
      _ = ∑' k : ℕ, δ * ‖b (R + k)‖ ^ 2 := tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, (‖b (R + k)‖ ^ 2 / 2 * energyRemainder Ψ N (g (R + k)) -
            2 * (∑' m : ℕ, ‖b m‖ ^ 2) * approxAdditivityEps η (R + k)) :=
          (htail_N.summable.mul_left δ).tsum_le_tsum hterm hsumm_rhs
      _ ≤ energyRemainder Ψ N fE := hle_rem
  exact ⟨fE, hfE_norm, hfE_diff_norm, hfE_rem⟩

/-! ### Residual Genericity of Slow-Decay Signals (Proposition 2.3) -/

/-- Under the local approximation criterion of Theorem 2.2, for any positive nonincreasing
null-sequence $E$, the set $Y_E = \{f \in L^2(\mathbb{R}^d) \mid W_N[\Psi](f) \in
\mathcal{O}(E_N)\}$ is a countable union of closed nowhere dense sets and its complement is dense in
$L^2(\mathbb{R}^d)$ (Proposition 2.3). -/
theorem dense_not_mem_decayRateSet {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (E : ℕ → ℝ) (hE : IsPosAntitoneNullSeq E)
    (happrox : ∀ g : L2Signal d, ∃ Cg > 0, ∃ δg > 0,
      ∀ E' : ℕ → ℝ, IsPosAntitoneNullSeq E' →
        Filter.liminf (fun N ↦ ((E N / E' N : ℝ) : EReal)) atTop = 0 →
        ∃ f : L2Signal d, ‖f - g‖ ^ 2 ≤ Cg * E' 1 ∧
          ∀ N ≥ 1, δg * E' N ≤ energyRemainder Ψ N f) :
    (∃ M : ℕ → Set (L2Signal d),
      (∀ p : ℕ, IsClosed (M p) ∧ IsNowhereDense (M p)) ∧
      decayRateSet Ψ E = ⋃ p : ℕ, M p) ∧
    Dense ((decayRateSet Ψ E)ᶜ) := by
  obtain ⟨hE_pos, hE_anti, hE_tend⟩ := isPosAntitoneNullSeq_iff.mp hE
  let M : ℕ → Set (L2Signal d) := fun p ↦
    {f : L2Signal d | ∀ N ≥ 1, energyRemainder Ψ N f ≤ (p : ℝ) * E N}
  have hM_closed : ∀ p : ℕ, IsClosed (M p) := fun p ↦ by
    have heq : M p = ⋂ N : ℕ, ⋂ (_ : 1 ≤ N),
        (energyRemainder Ψ N) ⁻¹' Set.Iic ((p : ℝ) * E N) := by ext f; simp [M]
    rw [heq]
    exact isClosed_iInter fun N ↦ isClosed_iInter fun _ ↦
      isClosed_Iic.preimage (continuous_energyRemainder χ Ψ (Set.subset_insert χ Ψ) N)
  have hM_nwd : ∀ p : ℕ, IsNowhereDense (M p) := fun p ↦ by
    rw [(hM_closed p).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro g hg_int
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior g hg_int
    obtain ⟨Cg, hCg, δg, hδg, hgen⟩ := happrox g
    let E' : ℕ → ℝ := fun N ↦
      if N ≤ 1 then ε ^ 2 / (2 * Cg) else (ε ^ 2 / (2 * Cg)) * Real.sqrt (E N / E 1)
    have hE'1 : E' 1 = ε ^ 2 / (2 * Cg) := by simp [E']
    have hE' : IsPosAntitoneNullSeq E' := by
      refine isPosAntitoneNullSeq_iff.mpr ⟨fun N hN ↦ ?_, fun m hm n hn hmn ↦ ?_, ?_⟩
      · by_cases hN1 : N ≤ 1
        · simp only [E', hN1, ↓reduceIte]
          exact div_pos (sq_pos_of_pos hε) (mul_pos zero_lt_two hCg)
        · simp only [E', hN1, ↓reduceIte]
          exact mul_pos (div_pos (sq_pos_of_pos hε) (mul_pos zero_lt_two hCg))
            (Real.sqrt_pos.mpr (div_pos (hE_pos N hN) (hE_pos 1 le_rfl)))
      · have hm1 : 1 ≤ m := hm
        have hn1 : 1 ≤ n := hn
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · by_cases hn_le : n ≤ 1
          · have hn_eq : n = 1 := by omega
            subst hn_eq; exact le_rfl
          · simp only [E', le_rfl, ↓reduceIte, hn_le]
            exact mul_le_of_le_one_right
              (div_nonneg (sq_nonneg _) (mul_pos zero_lt_two hCg).le)
              (Real.sqrt_le_one.mpr ((div_le_one (hE_pos 1 le_rfl)).mpr
                (hE_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn1) hmn)))
        · have hm_gt : ¬ m ≤ 1 := by omega
          have hn_gt : ¬ n ≤ 1 := by omega
          simp only [E', hm_gt, hn_gt, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (hE_anti (Set.mem_Ici.mpr hm1) (Set.mem_Ici.mpr hn1) hmn) (hE_pos 1 le_rfl).le))
            (div_nonneg (sq_nonneg _) (mul_pos zero_lt_two hCg).le)
      · have htend_sqrt : Tendsto (fun N : ℕ ↦ (ε ^ 2 / (2 * Cg)) * Real.sqrt (E N / E 1))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun N : ℕ ↦ E N / E 1) atTop (𝓝 0) := by
            simpa using hE_tend.div_const (E 1)
          have h2 : Tendsto (fun N : ℕ ↦ Real.sqrt (E N / E 1)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
          simpa using h2.const_mul (ε ^ 2 / (2 * Cg))
        refine htend_sqrt.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
        have hN_gt : ¬ N ≤ 1 := by omega
        simp [E', hN_gt]
    have htend_ratio : Tendsto (fun N : ℕ ↦ E N / E' N) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun N : ℕ ↦ (2 * Cg * Real.sqrt (E 1) / ε ^ 2) * Real.sqrt (E N))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ Real.sqrt (E N)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hE_tend
        simpa using h1.const_mul (2 * Cg * Real.sqrt (E 1) / ε ^ 2)
      refine ht0.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
      have hN_gt : ¬ N ≤ 1 := by omega
      have hEN : 0 < E N := hE_pos N (by omega)
      have hE1 : 0 < E 1 := hE_pos 1 le_rfl
      simp only [E', hN_gt, ↓reduceIte, Real.sqrt_div hEN.le (E 1)]
      have hsq_EN : Real.sqrt (E N) * Real.sqrt (E N) = E N := Real.mul_self_sqrt hEN.le
      have hne1 : Real.sqrt (E N) ≠ 0 := (Real.sqrt_pos.mpr hEN).ne'
      have hne2 : Real.sqrt (E 1) ≠ 0 := (Real.sqrt_pos.mpr hE1).ne'
      have hCg_ne : Cg ≠ 0 := hCg.ne'
      have hε_ne : ε ≠ 0 := hε.ne'
      calc (2 * Cg * Real.sqrt (E 1) / ε ^ 2) * Real.sqrt (E N)
          = (2 * Cg * Real.sqrt (E 1) / ε ^ 2) * (Real.sqrt (E N) * Real.sqrt (E N) /
              Real.sqrt (E N)) := by field_simp
        _ = E N / (ε ^ 2 / (2 * Cg) * (Real.sqrt (E N) / Real.sqrt (E 1))) := by
              rw [hsq_EN]; field_simp
    obtain ⟨f, hf_dist, hf_rem⟩ :=
      hgen E' hE' (EReal.tendsto_coe.mpr htend_ratio).liminf_eq
    have hf_M : f ∈ M p := interior_subset (hball (Metric.mem_ball.mpr (by
      rw [dist_eq_norm]
      have hsq : ‖f - g‖ ^ 2 < ε ^ 2 := calc
        ‖f - g‖ ^ 2 ≤ Cg * E' 1 := hf_dist
        _ = ε ^ 2 / 2 := by rw [hE'1]; field_simp [hCg.ne']
        _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq)))
    have htend_mul : Tendsto (fun N : ℕ ↦ ((p : ℝ) + 1) * (E N / E' N)) atTop (𝓝 0) := by
      simpa using htend_ratio.const_mul ((p : ℝ) + 1)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend_mul.eventually (eventually_lt_nhds hδg))
    let N := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hlt : ((p : ℝ) + 1) * (E N / E' N) < δg := hN₀ N (le_max_left N₀ 1)
    have hE'N : 0 < E' N := (isPosAntitoneNullSeq_iff.mp hE').1 N hN1
    have h1 : ((p : ℝ) + 1) * E N < δg * E' N := by rwa [mul_div_assoc', div_lt_iff₀ hE'N] at hlt
    linarith [hf_M N hN1, hf_rem N hN1, hE_pos N hN1]
  have hY_eq : decayRateSet Ψ E = ⋃ p : ℕ, M p := by
    ext f
    simp only [mem_decayRateSet_iff, isOrderSeq_iff, Set.mem_iUnion, Set.mem_ofPred_eq, M]
    constructor
    · rintro ⟨C, hC, N₀, hN₀, hbound⟩
      obtain ⟨p, hp⟩ := exists_nat_gt (C + ∑ N ∈ Finset.Ico 1 N₀, energyRemainder Ψ N f / E N)
      refine ⟨p, fun N hN ↦ ?_⟩
      by_cases hNN₀ : N₀ ≤ N
      · have hsum_nn : 0 ≤ ∑ N ∈ Finset.Ico 1 N₀, energyRemainder Ψ N f / E N :=
          Finset.sum_nonneg fun j hj ↦ div_nonneg (energyRemainder_nonneg Ψ j f)
            (hE_pos j (Finset.mem_Ico.mp hj).1).le
        exact (hbound N hNN₀).trans (mul_le_mul_of_nonneg_right (by linarith) (hE_pos N hN).le)
      · have hterm := Finset.single_le_sum (fun j hj ↦ div_nonneg (energyRemainder_nonneg Ψ j f)
          (hE_pos j (Finset.mem_Ico.mp hj).1).le) (Finset.mem_Ico.mpr ⟨hN, not_le.mp hNN₀⟩)
        exact (div_le_iff₀ (hE_pos N hN)).mp (by linarith)
    · rintro ⟨p, hp⟩
      exact ⟨max (p : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), 1, le_rfl,
        fun N hN ↦ (hp N hN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hE_pos N hN).le)⟩
  have hdense : Dense ((decayRateSet Ψ E)ᶜ) := by
    rw [hY_eq, ← interior_compl_eq_empty_iff_dense]
    simpa only [compl_compl] using interior_iUnion_of_isClosed hM_closed hM_nwd
  exact ⟨⟨M, fun p ↦ ⟨hM_closed p, hM_nwd p⟩, hY_eq⟩, hdense⟩

end Papers.arxiv_2406_05121
