module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos,
"Shadowing and Stability of Non-Invertible p-adic Dynamics", arXiv:2408.04779 (2026-04-29),
https://arxiv.org/abs/2408.04779. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_04779.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Strong Lipschitz Structural Stability of Left-Invertible $p$-adic Contractions

Formalization of the open bi-Lipschitz contraction lemmas, Lipschitz perturbation invariance,
iterated-range domain decomposition, and strong Lipschitz structural stability theorem for
bi-Lipschitz contractions on $\mathbb{Z}_p$ and scaling bi-Lipschitz contractions on
$\mathbb{Q}_p$.

## Main declarations

- `isOpenMap_of_isBiLipschitzContraction_isOpen_range`,
  `exists_isRhoOpen_range_of_isBiLipschitzContraction_isScaling_padic`,
  `exists_isRhoOpen_range_of_isBiLipschitzContraction_isScaling_padicInt`:
  openness of bi-Lipschitz contractions with open range and $\rho$-openness of the image of
  scaling bi-Lipschitz contractions on $\mathbb{Q}_p$ and $\mathbb{Z}_p$.
- `isBiLipschitzContraction_add_of_isDeltaLipschitz`, `range_add_eq_of_isRhoOpen`: persistence of
  bi-Lipschitz contraction constants and image invariance under small $\delta$-Lipschitz
  perturbations.
- `isScaling_add_and_norm_iterate_eq_padicInt`, `isScaling_add_and_norm_iterate_eq_padic`:
  persistence of scaling and iterate-distance equality under $\delta$-Lipschitz perturbations.
- `complRange`, `wanderingSet`, `coreSet`, `coreHomeomorph`, `lemma_domain_of_contraction`,
  `lemma_domain_of_contraction_padicInt`,
  `not_homeo_coreSet_lemma_domain_of_contraction_padic`:
  wandering/core domain partition and core homeomorphism for left-invertible contractions, the
  unconditional $\mathbb{Z}_p$ specialization, and the $\mathbb{Q}_p$ counterexample when left
  inverse continuity is omitted.
- `theorem3_contractions_padicInt`, `theorem3_contractions_padic`: strong Lipschitz structural
  stability for open bi-Lipschitz contractions on $\mathbb{Z}_p$ and scaling open bi-Lipschitz
  contractions on $\mathbb{Q}_p$.

## Source correspondence

- `arXiv:2408.04779` (compiled `.tex`): Section 3 and Section 4.

## Formalization Notes

In `\label{Lem2_Domain of the Contraction}`, the homeomorphism claim $R : B_R \to B_R$ requires a
continuous left inverse on $R(\mathbb{Q}_p)$ over $\mathbb{Q}_p$ (disproved without continuity by
`not_homeo_coreSet_lemma_domain_of_contraction_padic`; automatic over compact $\mathbb{Z}_p$ in
`lemma_domain_of_contraction_padicInt`). See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Dynamics.PadicNonInvertible

/-! ### Auxiliary ultrametric, iteration, and compact-isometry helpers -/

private lemma norm_sub_le_max {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (x y : X) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (by simp)

private lemma norm_iterate_le_pow_mul {X : Type*} [NormedAddCommGroup X] {R : X → X} {c : ℝ}
    (hc0 : 0 ≤ c) (hR : ∀ x y, ‖R x - R y‖ ≤ c * ‖x - y‖) (n : ℕ) (x y : X) :
    ‖R^[n] x - R^[n] y‖ ≤ c ^ n * ‖x - y‖ := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    exact (hR _ _).trans ((mul_le_mul_of_nonneg_left ih hc0).trans_eq (mul_assoc _ _ _).symm)

private lemma pow_mul_le_norm_iterate {X : Type*} [NormedAddCommGroup X] {R : X → X} {c : ℝ}
    (hc0 : 0 ≤ c) (hR : ∀ x y, c * ‖x - y‖ ≤ ‖R x - R y‖) (n : ℕ) (x y : X) :
    c ^ n * ‖x - y‖ ≤ ‖R^[n] x - R^[n] y‖ := by
  induction n with | zero => simp | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    exact ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ih hc0)).trans (hR _ _)

private lemma isOpenMap_iterate {X : Type*} [TopologicalSpace X] {T : X → X} (hT : IsOpenMap T)
    (n : ℕ) : IsOpenMap (T^[n]) := fun U hU ↦ by
  induction n with
  | zero => simpa using hU
  | succ n ih => rw [Function.iterate_succ', image_comp]; exact hT _ ih

private lemma isometry_surjective_of_compactSpace {K : Type*} [MetricSpace K] [CompactSpace K]
    {f : K → K} (hf : Isometry f) : Function.Surjective f := by
  intro y; by_contra hy
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isCompact_range hf.continuous).isClosed.isOpen_compl y hy
  have hge : ∀ z : K, ε ≤ dist y (f z) :=
    fun z ↦ not_lt.mp fun hlt ↦ hball (Metric.mem_ball'.mpr hlt) ⟨z, rfl⟩
  obtain ⟨_, -, φ, hφmono, hφlim⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (f^[n] y))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφlim.cauchySeq ε hε
  have hlt : dist (f^[φ (N + 1)] y) (f^[φ N] y) < ε := hN (N + 1) (Nat.le_succ N) N le_rfl
  have hφlt : φ N < φ (N + 1) := hφmono (Nat.lt_succ_self N)
  set k : ℕ := φ (N + 1) - φ N - 1
  have hiter_dist : ∀ m u v, dist (f^[m] u) (f^[m] v) = dist u v := fun m u v ↦ by
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', hf.dist_eq, ih]
  rw [show φ (N + 1) = φ N + (k + 1) by omega, Function.iterate_add_apply, hiter_dist,
    Function.iterate_succ_apply', dist_comm] at hlt
  exact (hlt.not_ge (hge (f^[k] y))).elim

/-! ### Lemma `Lem2_Open bi-Lipschitz Contractions` -/

section OpenBiLipschitz

/-- A bi-Lipschitz contraction on a normed additive group with open image is an open mapping. -/
theorem isOpenMap_of_isBiLipschitzContraction_isOpen_range {X : Type*} [NormedAddCommGroup X]
    {c₁ c₂ : ℝ} {R : X → X} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hopen : IsOpen (Set.range R)) : IsOpenMap R := by
  obtain ⟨hc₁, _, _, hlip⟩ := isBiLipschitzContraction_iff.mp hR
  intro U hU; refine Metric.isOpen_iff.mpr fun y₀ ⟨x₀, hx₀U, hx₀⟩ ↦ ?_; subst hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨ε, hε, hrange⟩ := Metric.isOpen_iff.mp hopen (R x₀) ⟨x₀, rfl⟩
  refine ⟨min (c₁ * r) ε, lt_min (mul_pos hc₁ hr) hε, fun y₁ hy₁ ↦ ?_⟩
  rw [Metric.mem_ball] at hy₁
  obtain ⟨x₁, rfl⟩ := hrange (Metric.mem_ball.mpr (hy₁.trans_le (min_le_right _ _)))
  exact ⟨x₁, hball (Metric.mem_ball.mpr (by
    simpa [dist_eq_norm] using (mul_lt_mul_iff_right₀ hc₁).mp ((hlip x₁ x₀).1.trans_lt
      (by simpa [dist_eq_norm] using hy₁.trans_le (min_le_left _ _))))), rfl⟩

private lemma exists_local_scaling_of_biLipschitz_scaling {p : ℕ} [hp : Fact p.Prime]
    {X : Type*} [NormedCommRing X] [NormMulClass X] [IsUltrametricDist X]
    {c₁ c₂ : ℝ} {R : X → X} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hscal : ∀ x₁ x₂ y₁ y₂ : X, ‖x₁ - x₂‖ = ‖y₁ - y₂‖ → ‖R x₁ - R x₂‖ = ‖R y₁ - R y₂‖)
    (hval : ∀ z : X, z = 0 ∨ ∃ m : ℤ, ‖z‖ = (p : ℝ) ^ m)
    (hequidist : ∀ (S : Finset X) (r : ℝ), 0 < r →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x - y‖ = r) → S.card ≤ p)
    (hpn : ∀ n : ℕ, ‖(p : X) ^ n‖ = (p : ℝ) ^ (-(n : ℤ))) (hp1 : ‖(p : X) - 1‖ = 1)
    (hfin : ∀ i j : Fin p, i ≠ j → ‖((i.1 : X) - (j.1 : X))‖ = 1) :
    ∃ (n₀ : ℕ) (l : ℤ), 1 ≤ l ∧ ∀ x₁ x₂ : X, ‖x₁ - x₂‖ ≤ (p : ℝ) ^ (-(n₀ : ℤ)) →
      ‖R x₁ - R x₂‖ = (p : ℝ) ^ (-l) * ‖x₁ - x₂‖ := by
  classical
  obtain ⟨hc₁0, _, hc₂1, hlip⟩ := isBiLipschitzContraction_iff.mp hR
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_gt1
  let a : ℕ → ℝ := fun n ↦ ‖R ((p : X) ^ n) - R 0‖
  have ha_eq : ∀ {x y : X} {n : ℕ}, ‖x - y‖ = (p : ℝ) ^ (-(n : ℤ)) → ‖R x - R y‖ = a n :=
    fun {x y n} hxy ↦ hscal x y ((p : X) ^ n) 0 (by simpa [sub_zero] using hxy.trans (hpn n).symm)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ (mul_pos hc₁0 (zpow_pos hp_pos (-(n : ℤ)))).trans_le
    (by simpa [a, sub_zero, hpn n] using (hlip ((p : X) ^ n) 0).1)
  have ha_lt : ∀ n : ℕ, a (n + 1) < a n := fun n ↦ by
    have hdiff : ‖(p : X) ^ (n + 1) - (p : X) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
      rw [pow_succ, ← mul_sub_one, norm_mul, hpn n, hp1, mul_one]
    have ha_le : a (n + 1) ≤ a n := by
      rw [show a (n + 1) = ‖(R ((p : X) ^ (n + 1)) - R ((p : X) ^ n)) +
        (R ((p : X) ^ n) - R 0)‖ by simp [a]]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [ha_eq hdiff, max_self])
    refine lt_of_le_of_ne ha_le fun heq ↦ ?_
    let f : Fin p × Fin p → X := fun q ↦ (q.1.1 : X) * (p : X) ^ n + (q.2.1 : X) * (p : X) ^ (n + 1)
    have hf_dist : ∀ q₁ q₂ : Fin p × Fin p, q₁ ≠ q₂ → ‖f q₁ - f q₂‖ = (p : ℝ) ^ (-(n : ℤ)) ∨
        ‖f q₁ - f q₂‖ = (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := fun q₁ q₂ hne ↦ by
      have hdecomp : f q₁ - f q₂ = ((q₁.1.1 : X) - (q₂.1.1 : X)) * (p : X) ^ n +
          ((q₁.2.1 : X) - (q₂.2.1 : X)) * (p : X) ^ (n + 1) := by dsimp only [f]; ring
      by_cases h1 : q₁.1 = q₂.1
      · right; rw [hdecomp, h1, sub_self, zero_mul, zero_add, norm_mul,
          hfin q₁.2 q₂.2 (fun h2 ↦ hne (Prod.ext h1 h2)), one_mul, hpn (n + 1)]
      · left; have hn1 : ‖((q₁.1.1 : X) - (q₂.1.1 : X)) * (p : X) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
          rw [norm_mul, hfin q₁.1 q₂.1 h1, one_mul, hpn n]
        have hn2 : ‖((q₁.2.1 : X) - (q₂.2.1 : X)) * (p : X) ^ (n + 1)‖ < (p : ℝ) ^ (-(n : ℤ)) := by
          by_cases h2 : q₁.2 = q₂.2
          · rw [h2, sub_self, zero_mul, norm_zero]; exact zpow_pos hp_pos _
          · rw [norm_mul, hfin q₁.2 q₂.2 h2, one_mul, hpn (n + 1)]
            exact (zpow_lt_zpow_iff_right₀ hp_gt1).mpr (by omega)
        rw [hdecomp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hn1]; exact hn2.ne'),
          hn1, max_eq_left hn2.le]
    have hinj : Function.Injective (fun q : Fin p × Fin p ↦ R (f q)) := fun q₁ q₂ hq ↦ by
      by_contra hne; dsimp only at hq
      have h0 : ‖R (f q₁) - R (f q₂)‖ = 0 := by rw [hq, sub_self, norm_zero]
      rcases hf_dist q₁ q₂ hne with hd | hd <;>
        [rw [ha_eq hd] at h0; rw [ha_eq hd] at h0] <;> exact (ha_pos _).ne' h0
    have hle_p := hequidist (Finset.univ.image (fun q : Fin p × Fin p ↦ R (f q))) (a n) (ha_pos n)
      fun x hx y hy hxy ↦ by
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hy
        rcases hf_dist q₁ q₂ (fun hq ↦ hxy (by rw [hq])) with hd | hd
        · exact ha_eq hd
        · rw [ha_eq hd, heq]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hle_p; have h2p : 2 ≤ p := hp.out.two_le; nlinarith
  have ha_zpow : ∀ n : ℕ, ∃ k : ℤ, a n = (p : ℝ) ^ k := fun n ↦
    (hval (R ((p : X) ^ n) - R 0)).resolve_left fun hz ↦ by
      have h0 := ha_pos n; dsimp only [a] at h0; rw [hz, norm_zero] at h0; exact lt_irrefl 0 h0
  let k : ℕ → ℤ := fun n ↦ (ha_zpow n).choose
  have hk_spec : ∀ n : ℕ, a n = (p : ℝ) ^ (k n) := fun n ↦ (ha_zpow n).choose_spec
  let e : ℕ → ℤ := fun n ↦ k n + n
  have he_anti : ∀ n : ℕ, e (n + 1) ≤ e n := fun n ↦ by
    have hklt : k (n + 1) < k n :=
      (zpow_lt_zpow_iff_right₀ hp_gt1).mp (by rw [← hk_spec (n + 1), ← hk_spec n]; exact ha_lt n)
    dsimp only [e]; omega
  obtain ⟨B, hB⟩ := PadicInt.exists_pow_neg_lt p hc₁0
  have he_bdd : ∀ n : ℕ, -(B : ℤ) ≤ e n := fun n ↦ by
    have hmul := (hlip ((p : X) ^ n) 0).1; rw [sub_zero, hpn n] at hmul
    change c₁ * (p : ℝ) ^ (-(n : ℤ)) ≤ a n at hmul
    rw [hk_spec n, show k n = e n + (-(n : ℤ)) by dsimp only [e]; omega, zpow_add₀ hp_pos.ne']
      at hmul
    exact ((zpow_lt_zpow_iff_right₀ hp_gt1).mp
      (hB.trans_le (le_of_mul_le_mul_right hmul (zpow_pos hp_pos _)))).le
  let d : ℕ → ℕ := fun n ↦ (e n + B).toNat
  obtain ⟨_, ⟨n₀, rfl⟩, hm⟩ := Nat.lt_wfRel.wf.has_min (Set.range d) ⟨d 0, 0, rfl⟩
  have he_const : ∀ n : ℕ, n₀ ≤ n → e n = e n₀ := fun n hn ↦ by
    have hdc : d n = d n₀ := le_antisymm (by induction hn with
      | refl => exact le_rfl | @step m _ ih =>
        exact (by dsimp only [d]; have := he_anti m; have := he_bdd (m + 1); omega :
          d (m + 1) ≤ d m).trans ih) (not_lt.mp (hm (d n) ⟨n, rfl⟩))
    have := he_bdd n; have := he_bdd n₀; dsimp only [d] at hdc; omega
  have hl_ge1 : 1 ≤ -e n₀ := by
    have hmul := (hlip ((p : X) ^ n₀) 0).2; rw [sub_zero, hpn n₀] at hmul
    change a n₀ ≤ c₂ * (p : ℝ) ^ (-(n₀ : ℤ)) at hmul
    rw [hk_spec n₀, show k n₀ = e n₀ + (-(n₀ : ℤ)) by dsimp only [e]; omega,
      zpow_add₀ hp_pos.ne'] at hmul
    have hlt := (zpow_lt_zpow_iff_right₀ hp_gt1).mp (by
      simpa using (le_of_mul_le_mul_right hmul (zpow_pos hp_pos _)).trans_lt hc₂1 :
      (p : ℝ) ^ (e n₀) < (p : ℝ) ^ (0 : ℤ)); omega
  refine ⟨n₀, -e n₀, hl_ge1, fun x₁ x₂ hle ↦ ?_⟩
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · simp
  · rcases hval (x₁ - x₂) with h0 | ⟨m, hm_norm⟩
    · exact absurd (sub_eq_zero.mp h0) hx
    · have hm_le : m ≤ -(n₀ : ℤ) := (zpow_le_zpow_iff_right₀ hp_gt1).mp (hm_norm ▸ hle)
      let n : ℕ := (-m).toNat
      have hnorm_x : ‖x₁ - x₂‖ = (p : ℝ) ^ (-(n : ℤ)) := by
        rw [hm_norm, show -(n : ℤ) = m by dsimp only [n]; omega]
      rw [ha_eq hnorm_x, hk_spec n, show k n = e n + (-(n : ℤ)) by dsimp only [e]; omega,
        he_const n (by dsimp only [n]; omega), zpow_add₀ hp_pos.ne', hnorm_x, neg_neg]

private lemma padic_norm_fin_sub_eq_one {p : ℕ} [hp : Fact p.Prime] {i j : Fin p} (hij : i ≠ j) :
    ‖((i.1 : ℚ_[p]) - (j.1 : ℚ_[p]))‖ = 1 := by
  have hd_ne : (i.1 : ℤ) - (j.1 : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (Int.natCast_inj.ne.mpr (Fin.val_injective.ne hij))
  have hndvd : ¬ ((p : ℤ) ∣ (i.1 : ℤ) - (j.1 : ℤ)) := by
    rintro ⟨q, hq⟩; have := i.2; have := j.2
    rcases le_or_gt q (-1) with hq1 | hq1
    · have : (p : ℤ) * q ≤ -(p : ℤ) := by nlinarith
      omega
    · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ q by omega) with rfl | hq2
      · rw [mul_zero] at hq; exact hd_ne hq
      · have : (p : ℤ) ≤ (p : ℤ) * q := by nlinarith
        omega
  simpa using le_antisymm (Padic.norm_int_le_one ((i.1 : ℤ) - (j.1 : ℤ)))
    (not_lt.mp fun hlt ↦ hndvd (Padic.norm_intCast_lt_one_iff.mp hlt))

private lemma padic_norm_p_sub_one {p : ℕ} [hp : Fact p.Prime] : ‖(p : ℚ_[p]) - 1‖ = 1 := by
  have hlt : ‖(p : ℚ_[p])‖ < ‖(1 : ℚ_[p])‖ := by
    rw [Padic.norm_p, norm_one]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  rw [norm_sub_rev, sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hlt.ne'), norm_neg,
    max_eq_left hlt.le, norm_one]

private lemma isRhoOpen_range_of_local_scaling {p : ℕ} [hp : Fact p.Prime]
    {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {R : X → X}
    (toPadic : X → ℚ_[p]) (htosub : ∀ a b, toPadic (a - b) = toPadic a - toPadic b)
    (htonorm : ∀ a, ‖toPadic a‖ = ‖a‖) {n₀ : ℕ} {l : ℤ}
    (ofPadic : ∀ q : ℚ_[p], ‖q‖ ≤ (p : ℝ) ^ (-(n₀ : ℤ)) → X)
    (hof : ∀ q hq, toPadic (ofPadic q hq) = q)
    (hK : IsCompact (Metric.closedBall (0 : X) ((p : ℝ) ^ (-(n₀ : ℤ)))))
    (hloc : ∀ x₁ x₂ : X, ‖x₁ - x₂‖ ≤ (p : ℝ) ^ (-(n₀ : ℤ)) →
      ‖R x₁ - R x₂‖ = (p : ℝ) ^ (-l) * ‖x₁ - x₂‖) : ∃ ρ > 0, IsRhoOpen (Set.range R) ρ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  let r₀ : ℝ := (p : ℝ) ^ (-(n₀ : ℤ)); let ρ : ℝ := (p : ℝ) ^ (-l - n₀)
  have hρ_pos : 0 < ρ := zpow_pos hp_pos _
  have hr₀_eq : (p : ℝ) ^ l * ρ = r₀ := by
    dsimp only [ρ, r₀]; rw [← zpow_add₀ hp_pos.ne', show l + (-l - n₀) = -(n₀ : ℤ) by ring]
  have hρ_eq : (p : ℝ) ^ (-l) * r₀ = ρ := by
    dsimp only [ρ, r₀]; rw [← zpow_add₀ hp_pos.ne', ← sub_eq_add_neg]
  have hmul_mem : ∀ w : X, ‖w‖ ≤ ρ → ‖(p : ℚ_[p]) ^ (-l) * toPadic w‖ ≤ r₀ := fun w hw ↦ by
    rw [norm_mul, Padic.norm_p_zpow, neg_neg, htonorm]
    exact (mul_le_mul_of_nonneg_left hw (zpow_nonneg hp_pos.le _)).trans_eq hr₀_eq
  refine ⟨ρ, hρ_pos, isRhoOpen_iff.mpr ⟨hρ_pos, fun y ⟨x, hx⟩ z hz ↦ ?_⟩⟩; subst hx
  let K : Set X := Metric.closedBall 0 r₀
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg_norm : ∀ u : K, ‖(p : ℚ_[p]) ^ (-l) * toPadic (R (x + u.1) - R x)‖ ≤ r₀ := fun u ↦ by
    have hu : ‖u.1‖ ≤ r₀ := by simpa [K] using Metric.mem_closedBall.mp u.2
    refine hmul_mem _ ?_
    rw [hloc (x + u.1) x (by rw [add_sub_cancel_left]; exact hu), add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left hu (zpow_nonneg hp_pos.le _)).trans_eq hρ_eq
  let g : K → K := fun u ↦ ⟨ofPadic _ (hg_norm u), by
    rw [Metric.mem_closedBall, dist_zero_right, ← htonorm, hof]; exact hg_norm u⟩
  have hg_iso : Isometry g := Isometry.of_dist_eq fun u v ↦ by
    have huv : ‖(x + u.1) - (x + v.1)‖ ≤ r₀ := by
      rw [add_sub_add_left_eq_sub]; exact (norm_sub_le_max u.1 v.1).trans (max_le
        (by simpa [K] using Metric.mem_closedBall.mp u.2)
        (by simpa [K] using Metric.mem_closedBall.mp v.2))
    rw [Subtype.dist_eq, dist_eq_norm, ← htonorm, htosub, hof, hof, ← mul_sub, ← htosub,
      show (R (x + u.1) - R x) - (R (x + v.1) - R x) = R (x + u.1) - R (x + v.1) by abel,
      norm_mul, Padic.norm_p_zpow, neg_neg, htonorm, hloc (x + u.1) (x + v.1) huv,
      add_sub_add_left_eq_sub, ← mul_assoc, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero,
      one_mul, Subtype.dist_eq, dist_eq_norm]
  have hw_norm : ‖(p : ℚ_[p]) ^ (-l) * toPadic (z - R x)‖ ≤ r₀ :=
    hmul_mem _ (by simpa [dist_eq_norm] using hz)
  obtain ⟨u, hu⟩ := isometry_surjective_of_compactSpace hg_iso ⟨ofPadic _ hw_norm, by
    rw [Metric.mem_closedBall, dist_zero_right, ← htonorm, hof]; exact hw_norm⟩
  have hpad : toPadic (R (x + u.1) - R x) = toPadic (z - R x) := by
    have h1 := congrArg (fun t : K ↦ toPadic t.1) hu; dsimp only [g] at h1; rw [hof, hof] at h1
    exact mul_left_cancel₀ (zpow_ne_zero (-l) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) h1
  exact ⟨x + u.1, sub_left_inj.mp (sub_eq_zero.mp (norm_eq_zero.mp (by
    rw [← htonorm, htosub, hpad, sub_self, norm_zero])))⟩

/-- A scaling bi-Lipschitz contraction on $\mathbb{Q}_p$ has $\rho$-open image for some
$\rho > 0$. -/
theorem exists_isRhoOpen_range_of_isBiLipschitzContraction_isScaling_padic
    {p : ℕ} [Fact p.Prime] {c₁ c₂ : ℝ} {R : ℚ_[p] → ℚ_[p]}
    (hR : IsBiLipschitzContraction c₁ c₂ R) (hscal : IsScaling p R) :
    ∃ ρ > 0, IsRhoOpen (Set.range R) ρ := by
  obtain ⟨_, _, _, hloc⟩ := exists_local_scaling_of_biLipschitz_scaling hR
    (isScaling_padic_iff.mp hscal) padic_norm_eq_zpow_or_zero
    (fun S r hr hS ↦ card_le_p_of_equidistant_padic hr hS)
    Padic.norm_p_pow padic_norm_p_sub_one (fun _ _ hij ↦ padic_norm_fin_sub_eq_one hij)
  exact isRhoOpen_range_of_local_scaling id (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun q _ ↦ q) (fun _ _ ↦ rfl) (isCompact_closedBall 0 _) hloc

/-- A scaling bi-Lipschitz contraction on $\mathbb{Z}_p$ has $\rho$-open image for some
$\rho > 0$. -/
theorem exists_isRhoOpen_range_of_isBiLipschitzContraction_isScaling_padicInt
    {p : ℕ} [hp : Fact p.Prime] {c₁ c₂ : ℝ} {R : ℤ_[p] → ℤ_[p]}
    (hR : IsBiLipschitzContraction c₁ c₂ R) (hscal : IsScaling p R) :
    ∃ ρ > 0, IsRhoOpen (Set.range R) ρ := by
  obtain ⟨n₀, _, _, hloc⟩ := exists_local_scaling_of_biLipschitz_scaling hR
    (isScaling_padicInt_iff.mp hscal)
    (fun z ↦ (padicInt_norm_eq_zpow_or_zero z).imp id fun ⟨n, hn⟩ ↦ ⟨-(n : ℤ), hn⟩)
    (fun S r hr hS ↦ card_le_p_of_equidistant_padicInt hr hS) PadicInt.norm_p_pow
    (by simpa [PadicInt.norm_def] using padic_norm_p_sub_one (p := p))
    (fun _ _ hij ↦ by simpa [PadicInt.norm_def] using padic_norm_fin_sub_eq_one (p := p) hij)
  have hr₀_le1 : (p : ℝ) ^ (-(n₀ : ℤ)) ≤ 1 := by
    rw [← zpow_zero (p : ℝ)]
    exact (zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mpr (by omega)
  exact isRhoOpen_range_of_local_scaling (↑) PadicInt.coe_sub (fun a ↦ PadicInt.norm_coe a)
    (fun q hq ↦ ⟨q, hq.trans hr₀_le1⟩) (fun _ _ ↦ rfl)
    (IsCompact.of_isClosed_subset isCompact_univ Metric.isClosed_closedBall (Set.subset_univ _))
    hloc

end OpenBiLipschitz

/-! ### Lemma `Lem2_Open bi-Lipschitz Contraction plus Lipschitz` -/

section BiLipschitzPlusLipschitz

private lemma norm_add_sub_add_eq_of_isDeltaLipschitz {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {c₁ δ : ℝ} {R φ : X → X} (hc₁ : 0 < c₁)
    (hlip : ∀ x y, c₁ * ‖x - y‖ ≤ ‖R x - R y‖) (hδ : δ ≤ c₁ / 2)
    (hφ : IsDeltaLipschitz φ δ) (x y : X) : ‖(R + φ) x - (R + φ) y‖ = ‖R x - R y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hlt : ‖φ x - φ y‖ < ‖R x - R y‖ := by
      calc ‖φ x - φ y‖ ≤ δ * ‖x - y‖ := (isDeltaLipschitz_iff.mp hφ).1 x y
        _ ≤ (c₁ / 2) * ‖x - y‖ := mul_le_mul_of_nonneg_right hδ hnorm_pos.le
        _ < c₁ * ‖x - y‖ := mul_lt_mul_of_pos_right (half_lt_self hc₁) hnorm_pos
        _ ≤ ‖R x - R y‖ := hlip x y
    rw [Pi.add_apply, Pi.add_apply, show R x + φ x - (R y + φ y) = (R x - R y) + (φ x - φ y) by
      abel, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

/-- Adding a $\delta$-Lipschitz perturbation with $\delta \le c_1 / 2$ preserves the
$(c_1, c_2)$-bi-Lipschitz contraction bounds on any ultrametric normed additive group. -/
theorem isBiLipschitzContraction_add_of_isDeltaLipschitz {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {c₁ c₂ δ : ℝ} {R φ : X → X} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hδ : δ ≤ c₁ / 2) (hφ : IsDeltaLipschitz φ δ) :
    IsBiLipschitzContraction c₁ c₂ (R + φ) := by
  obtain ⟨hc₁, hc₁₂, hc₂, hlip⟩ := isBiLipschitzContraction_iff.mp hR
  refine isBiLipschitzContraction_iff.mpr ⟨hc₁, hc₁₂, hc₂, fun x y ↦ ?_⟩
  rw [norm_add_sub_add_eq_of_isDeltaLipschitz hc₁ (fun u v ↦ (hlip u v).1) hδ hφ x y]
  exact hlip x y

/-- If $R(X)$ is $\rho$-open and $\varphi \in \mathrm{Lip}_\delta(X)$ with
$0 < \delta \le \min\{c_1 / 2, \rho / 2\}$, then $(R + \varphi)(X) = R(X)$. -/
theorem range_add_eq_of_isRhoOpen {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {c₁ c₂ ρ δ : ℝ} {R φ : X → X}
    (hR : IsBiLipschitzContraction c₁ c₂ R) (hρ : IsRhoOpen (Set.range R) ρ)
    (hδ0 : 0 < δ) (hδc : δ ≤ c₁ / 2) (hδρ : δ ≤ ρ / 2) (hφ : IsDeltaLipschitz φ δ) :
    Set.range (R + φ) = Set.range R := by
  obtain ⟨hc₁, _, _, hlip⟩ := isBiLipschitzContraction_iff.mp hR
  obtain ⟨hρ_pos, hρ_sub⟩ := isRhoOpen_iff.mp hρ
  obtain ⟨hφ_lip, hφ_sup⟩ := isDeltaLipschitz_iff.mp hφ
  have hδ_le_ρ : δ ≤ ρ := hδρ.trans (half_le_self hρ_pos.le)
  ext z; constructor
  · rintro ⟨x, rfl⟩; exact hρ_sub (R x) ⟨x, rfl⟩
      (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using (hφ_sup x).trans hδ_le_ρ))
  · intro hz
    let L : Set.range R → X := fun y ↦ y.2.choose
    have hRL : ∀ y : Set.range R, R (L y) = y.1 := fun y ↦ y.2.choose_spec
    let H : Set.range R → Set.range R := fun y ↦ ⟨z - φ (L y), hρ_sub z hz
      (Metric.mem_closedBall.mpr (by
        simpa [dist_eq_norm, norm_neg] using (hφ_sup (L y)).trans hδ_le_ρ))⟩
    let K : ℝ≥0 := ⟨δ / c₁, div_nonneg hδ0.le hc₁.le⟩
    have hH_contr : ContractingWith K H := by
      refine ⟨by change δ / c₁ < 1; rw [div_lt_one hc₁]; exact hδc.trans_lt (half_lt_self hc₁),
        LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm,
        show (z - φ (L y₁)) - (z - φ (L y₂)) = φ (L y₂) - φ (L y₁) by abel]
      have hL : c₁ * ‖L y₁ - L y₂‖ ≤ dist y₁ y₂ := by
        rw [Subtype.dist_eq, dist_eq_norm, ← hRL y₁, ← hRL y₂]; exact (hlip _ _).1
      calc ‖φ (L y₂) - φ (L y₁)‖ ≤ δ * ‖L y₂ - L y₁‖ := hφ_lip (L y₂) (L y₁)
        _ = (δ / c₁) * (c₁ * ‖L y₁ - L y₂‖) := by rw [norm_sub_rev]; field_simp [hc₁.ne']
        _ ≤ (K : ℝ) * dist y₁ y₂ := mul_le_mul_of_nonneg_left hL (div_nonneg hδ0.le hc₁.le)
    have _ : Nonempty (Set.range R) := ⟨⟨z, hz⟩⟩
    have _ : CompleteSpace (Set.range R) := hR.isClosed_range.completeSpace_coe
    let y₀ : Set.range R := ContractingWith.fixedPoint H hH_contr
    have hy₀ : z - φ (L y₀) = R (L y₀) :=
      (congrArg Subtype.val hH_contr.fixedPoint_isFixedPt).trans (hRL y₀).symm
    exact ⟨L y₀, by rw [Pi.add_apply, ← hy₀, sub_add_cancel]⟩

/-- Specialization of `isBiLipschitzContraction_add_of_isDeltaLipschitz` to $\mathbb{Z}_p$. -/
theorem isBiLipschitzContraction_add_of_isDeltaLipschitz_padicInt {p : ℕ} [Fact p.Prime]
    {c₁ c₂ δ : ℝ} {R φ : ℤ_[p] → ℤ_[p]} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hδ : δ ≤ c₁ / 2) (hφ : IsDeltaLipschitz φ δ) :
    IsBiLipschitzContraction c₁ c₂ (R + φ) :=
  isBiLipschitzContraction_add_of_isDeltaLipschitz hR hδ hφ

/-- Specialization of `isBiLipschitzContraction_add_of_isDeltaLipschitz` to $\mathbb{Q}_p$. -/
theorem isBiLipschitzContraction_add_of_isDeltaLipschitz_padic {p : ℕ} [Fact p.Prime]
    {c₁ c₂ δ : ℝ} {R φ : ℚ_[p] → ℚ_[p]} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hδ : δ ≤ c₁ / 2) (hφ : IsDeltaLipschitz φ δ) :
    IsBiLipschitzContraction c₁ c₂ (R + φ) :=
  isBiLipschitzContraction_add_of_isDeltaLipschitz hR hδ hφ

/-- Specialization of `range_add_eq_of_isRhoOpen` to $\mathbb{Z}_p$. -/
theorem range_add_eq_of_isRhoOpen_padicInt {p : ℕ} [Fact p.Prime] {c₁ c₂ ρ δ : ℝ}
    {R φ : ℤ_[p] → ℤ_[p]} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hρ : IsRhoOpen (Set.range R) ρ) (hδ0 : 0 < δ) (hδc : δ ≤ c₁ / 2) (hδρ : δ ≤ ρ / 2)
    (hφ : IsDeltaLipschitz φ δ) : Set.range (R + φ) = Set.range R :=
  range_add_eq_of_isRhoOpen hR hρ hδ0 hδc hδρ hφ

/-- Specialization of `range_add_eq_of_isRhoOpen` to $\mathbb{Q}_p$. -/
theorem range_add_eq_of_isRhoOpen_padic {p : ℕ} [Fact p.Prime] {c₁ c₂ ρ δ : ℝ}
    {R φ : ℚ_[p] → ℚ_[p]} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hρ : IsRhoOpen (Set.range R) ρ) (hδ0 : 0 < δ) (hδc : δ ≤ c₁ / 2) (hδρ : δ ≤ ρ / 2)
    (hφ : IsDeltaLipschitz φ δ) : Set.range (R + φ) = Set.range R :=
  range_add_eq_of_isRhoOpen hR hρ hδ0 hδc hδρ hφ

end BiLipschitzPlusLipschitz

/-! ### Lemma `Lem2_Scaling Contraction plus Lipschitz` -/

section ScalingPlusLipschitz

private lemma isScaling_add_and_norm_iterate_eq_aux {p : ℕ} {X : Type*}
    [NormedAddCommGroup X] [IsUltrametricDist X] {c₁ δ : ℝ} {R φ : X → X}
    (hc₁0 : 0 < c₁) (hlip : ∀ x y, c₁ * ‖x - y‖ ≤ ‖R x - R y‖)
    (hscal : IsScaling p R) (hδ : δ ≤ c₁ / 2) (hφ : IsDeltaLipschitz φ δ) :
    IsScaling p (R + φ) ∧
      ∀ (n : ℕ) (x y : X), ‖(R + φ)^[n] x - (R + φ)^[n] y‖ = ‖R^[n] x - R^[n] y‖ := by
  obtain ⟨κ, hκ_val, hκ⟩ := isScaling_iff.mp hscal
  have hT_eq : ∀ u v : X, ‖(R + φ) u - (R + φ) v‖ = ‖R u - R v‖ :=
    norm_add_sub_add_eq_of_isDeltaLipschitz hc₁0 hlip hδ hφ
  refine ⟨isScaling_iff.mpr ⟨κ, hκ_val, fun x y hxy ↦ ?_⟩, fun n x y ↦ ?_⟩
  · rw [hT_eq x y, hκ x y hxy]
  · induction n with
    | zero => rfl
    | succ n ih =>
      simp_rw [Function.iterate_succ_apply']; rw [hT_eq]
      rcases eq_or_ne ((R + φ)^[n] x) ((R + φ)^[n] y) with heq | hne
      · have hReq : R^[n] x = R^[n] y :=
          sub_eq_zero.mp (norm_eq_zero.mp (by rw [← ih, heq, sub_self, norm_zero]))
        simp [heq, hReq]
      · have hRne : R^[n] x ≠ R^[n] y := fun h ↦ hne (sub_eq_zero.mp (norm_eq_zero.mp (by
          rw [ih, h, sub_self, norm_zero])))
        rw [hκ _ _ hne, hκ _ _ hRne, ih]

/-- Adding a $\delta$-Lipschitz perturbation ($\delta \le c_1 / 2$) to a $p$-scaling map on
$\mathbb{Z}_p$ satisfying the lower bi-Lipschitz bound $c_1 > 0$ preserves $p$-scaling and all
iterate pairwise norms. -/
theorem isScaling_add_and_norm_iterate_eq_padicInt {p : ℕ} [Fact p.Prime] {c₁ δ : ℝ}
    {R φ : ℤ_[p] → ℤ_[p]} (hc₁0 : 0 < c₁) (hlip : ∀ x y, c₁ * ‖x - y‖ ≤ ‖R x - R y‖)
    (hscal : IsScaling p R) (hδ : δ ≤ c₁ / 2) (hφ : IsDeltaLipschitz φ δ) :
    IsScaling p (R + φ) ∧
      ∀ (n : ℕ) (x y : ℤ_[p]), ‖(R + φ)^[n] x - (R + φ)^[n] y‖ = ‖R^[n] x - R^[n] y‖ :=
  isScaling_add_and_norm_iterate_eq_aux hc₁0 hlip hscal hδ hφ

/-- Adding a $\delta$-Lipschitz perturbation ($\delta \le c_1 / 2$) to a $p$-scaling map on
$\mathbb{Q}_p$ satisfying the lower bi-Lipschitz bound $c_1 > 0$ preserves $p$-scaling and all
iterate pairwise norms. -/
theorem isScaling_add_and_norm_iterate_eq_padic {p : ℕ} [Fact p.Prime] {c₁ δ : ℝ}
    {R φ : ℚ_[p] → ℚ_[p]} (hc₁0 : 0 < c₁) (hlip : ∀ x y, c₁ * ‖x - y‖ ≤ ‖R x - R y‖)
    (hscal : IsScaling p R) (hδ : δ ≤ c₁ / 2) (hφ : IsDeltaLipschitz φ δ) :
    IsScaling p (R + φ) ∧
      ∀ (n : ℕ) (x y : ℚ_[p]), ‖(R + φ)^[n] x - (R + φ)^[n] y‖ = ‖R^[n] x - R^[n] y‖ :=
  isScaling_add_and_norm_iterate_eq_aux hc₁0 hlip hscal hδ hφ

end ScalingPlusLipschitz

/-! ### Lemma `Lem2_Domain of the Contraction` -/

section DomainOfContraction

/-- Complement of the range of $R : X \to X$, i.e., $\mathcal{V} = X \setminus R(X)$. -/
def complRange {X : Type*} (R : X → X) : Set X := (Set.range R)ᶜ

/-- Definitional unfolding of `complRange`. -/
theorem complRange_def {X : Type*} (R : X → X) : complRange R = (Set.range R)ᶜ := by rfl

/-- Membership characterization of `complRange`. -/
@[simp, grind =] theorem mem_complRange_iff {X : Type*} {R : X → X} {x : X} :
    x ∈ complRange R ↔ x ∉ Set.range R := Iff.rfl

/-- Forward-orbit wandering set $A_R = \bigcup_{n \in \mathbb{N}} R^n(\mathcal{V})$. -/
def wanderingSet {X : Type*} (R : X → X) : Set X := ⋃ n : ℕ, R^[n] '' complRange R

/-- Definitional unfolding of `wanderingSet`. -/
theorem wanderingSet_def {X : Type*} (R : X → X) :
    wanderingSet R = ⋃ n : ℕ, R^[n] '' complRange R := by rfl

/-- Membership characterization of `wanderingSet`. -/
@[simp, grind =] theorem mem_wanderingSet_iff {X : Type*} {R : X → X} {x : X} :
    x ∈ wanderingSet R ↔ ∃ n : ℕ, ∃ v, v ∉ Set.range R ∧ R^[n] v = x := by
  rw [wanderingSet_def, Set.mem_iUnion]; simp [complRange_def]

/-- Core invariant domain $B_R = X \setminus A_R$. -/
def coreSet {X : Type*} (R : X → X) : Set X := (wanderingSet R)ᶜ

/-- Definitional unfolding of `coreSet`. -/
theorem coreSet_def {X : Type*} (R : X → X) : coreSet R = (wanderingSet R)ᶜ := by rfl

/-- Membership characterization of `coreSet`. -/
@[simp, grind =] theorem mem_coreSet_iff {X : Type*} {R : X → X} {x : X} :
    x ∈ coreSet R ↔ ∀ n : ℕ, ∀ v, v ∉ Set.range R → R^[n] v ≠ x := by
  rw [coreSet_def, Set.mem_compl_iff, mem_wanderingSet_iff]; push Not; rfl

/-- Partition union identity $B_R \cup A_R = X$. -/
theorem coreSet_union_wanderingSet {X : Type*} (R : X → X) :
    coreSet R ∪ wanderingSet R = Set.univ := by rw [coreSet_def, Set.compl_union_self]

/-- The core domain $B_R$ is disjoint from each iterated complement $R^n(\mathcal{V})$. -/
theorem disjoint_coreSet_iter_complRange {X : Type*} (R : X → X) (n : ℕ) :
    Disjoint (coreSet R) (R^[n] '' complRange R) := by
  rw [coreSet_def, Set.disjoint_compl_left_iff_subset, wanderingSet_def]
  exact Set.subset_iUnion (fun i ↦ R^[i] '' complRange R) n

/-- Explicit range-difference characterization $R^n(\mathcal{V}) = R^n(X) \setminus R^{n+1}(X)$
for an injective map $R$. -/
theorem iter_complRange_eq_range_sdiff {X : Type*} {R : X → X}
    (hR : Function.Injective R) (n : ℕ) :
    R^[n] '' complRange R = Set.range (R^[n]) \ Set.range (R^[n + 1]) := by
  ext y; constructor
  · rintro ⟨v, hv, rfl⟩; refine ⟨⟨v, rfl⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    rw [Function.iterate_succ_apply] at hw; exact hv ⟨w, hR.iterate n hw⟩
  · rintro ⟨⟨v, rfl⟩, hnot⟩
    exact ⟨v, fun ⟨w, hw⟩ ↦ hnot ⟨w, by rw [Function.iterate_succ_apply, hw]⟩, rfl⟩

/-- For injective $R$, the sets $R^n(\mathcal{V})$ ($n \in \mathbb{N}$) are pairwise disjoint. -/
theorem pairwise_disjoint_iter_complRange {X : Type*} {R : X → X} (hR : Function.Injective R) :
    Pairwise (fun m n : ℕ ↦ Disjoint (R^[m] '' complRange R) (R^[n] '' complRange R)) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [iter_complRange_eq_range_sdiff hR m, iter_complRange_eq_range_sdiff hR n]
  refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy1.2 ?_
  obtain ⟨u, rfl⟩ := hy2.1; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hlt : m + 1 ≤ n)
  rw [Nat.add_comm k m.succ, Nat.succ_eq_add_one] at hk
  exact ⟨R^[k] u, by rw [← Function.iterate_add_apply, ← hk]⟩

/-- For injective $R$, the core domain equals $\bigcap_{n \in \mathbb{N}} R^n(X)$. -/
theorem coreSet_eq_iInter_range {X : Type*} {R : X → X} (hR : Function.Injective R) :
    coreSet R = ⋂ n : ℕ, Set.range (R^[n]) := by
  ext x; rw [Set.mem_iInter, mem_coreSet_iff]; constructor
  · intro hx n; induction n with | zero => exact ⟨x, rfl⟩ | succ n ih =>
      obtain ⟨u, rfl⟩ := ih
      by_cases hu : u ∈ Set.range R
      · obtain ⟨w, rfl⟩ := hu; exact ⟨w, (Function.iterate_succ_apply R n w).symm⟩
      · exact absurd rfl (hx n u hu)
  · intro hx n v hv hnv; obtain ⟨w, hw⟩ := hx (n + 1)
    rw [Function.iterate_succ_apply] at hw; exact hv ⟨w, hR.iterate n (hw.trans hnv.symm)⟩

/-- The unique fixed point of a left-invertible contraction lies in the core domain $B_R$. -/
theorem fixedPoint_mem_coreSet {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {R : X → X} (hR : IsContraction R) (hRinj : Function.Injective R) :
    hR.fixedPoint ∈ coreSet R := by
  rw [coreSet_eq_iInter_range hRinj, Set.mem_iInter]
  exact fun n ↦ ⟨hR.fixedPoint, Function.IsFixedPt.iterate hR.fixedPoint_spec n⟩

/-- Bundled homeomorphism $R : B_R \simeq_t B_R$ for a continuous map $R$ with a continuous left
inverse on its range. -/
noncomputable def coreHomeomorph {X : Type*} [TopologicalSpace X] {R : X → X} (hR : Continuous R)
    (hL : ∃ L : Set.range R → X, Continuous L ∧ ∀ x, L ⟨R x, ⟨x, rfl⟩⟩ = x) :
    coreSet R ≃ₜ coreSet R := by
  classical
  let L : Set.range R → X := hL.choose; have hLR : ∀ x, L ⟨R x, ⟨x, rfl⟩⟩ = x := hL.choose_spec.2
  have hRinj : Function.Injective R := fun x y hxy ↦ by
    have h1 := congrArg L (Subtype.ext hxy : (⟨R x, ⟨x, rfl⟩⟩ : Set.range R) = ⟨R y, ⟨y, rfl⟩⟩)
    rwa [hLR, hLR] at h1
  have hmap : ∀ x ∈ coreSet R, R x ∈ coreSet R := fun x hx ↦ by
    rw [coreSet_eq_iInter_range hRinj, Set.mem_iInter] at hx ⊢
    intro n; cases n with | zero => exact ⟨R x, rfl⟩ | succ n =>
      obtain ⟨u, hu⟩ := hx n; exact ⟨u, by rw [Function.iterate_succ_apply', hu]⟩
  have hcore_range : ∀ y ∈ coreSet R, y ∈ Set.range R := fun y hy ↦ by
    rw [coreSet_eq_iInter_range hRinj, Set.mem_iInter] at hy; simpa using hy 1
  have hRL_core : ∀ (y : X) (hy : y ∈ Set.range R), R (L ⟨y, hy⟩) = y := fun y ⟨u, hu⟩ ↦ by
    subst hu; rw [hLR]
  have hinv_mem : ∀ (y : X) (hy : y ∈ coreSet R), L ⟨y, hcore_range y hy⟩ ∈ coreSet R :=
    fun y hy ↦ by
      have hy_range := hcore_range y hy; rw [coreSet_eq_iInter_range hRinj, Set.mem_iInter] at hy ⊢
      intro n; obtain ⟨w, hw⟩ := hy (n + 1)
      rw [Function.iterate_succ_apply', ← hRL_core y hy_range] at hw; exact ⟨w, hRinj hw⟩
  exact ⟨⟨fun x ↦ ⟨R x.1, hmap x.1 x.2⟩, fun y ↦ ⟨L ⟨y.1, hcore_range y.1 y.2⟩, hinv_mem y.1 y.2⟩,
      fun x ↦ Subtype.ext (hLR x.1), fun y ↦ Subtype.ext (hRL_core y.1 (hcore_range y.1 y.2))⟩,
    (hR.comp continuous_subtype_val).subtype_mk _,
    (hL.choose_spec.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

/-- Subtype-coercion evaluation of `coreHomeomorph`. -/
@[simp] theorem coe_coreHomeomorph {X : Type*} [TopologicalSpace X] {R : X → X}
    (hR : Continuous R)
    (hL : ∃ L : Set.range R → X, Continuous L ∧ ∀ x, L ⟨R x, ⟨x, rfl⟩⟩ = x)
    (x : coreSet R) : ((coreHomeomorph hR hL x : coreSet R) : X) = R x.1 := by rfl

/-- Applying $R$ to the inverse image under `coreHomeomorph` recovers the point. -/
theorem apply_coe_coreHomeomorph_symm {X : Type*} [TopologicalSpace X] {R : X → X}
    (hR : Continuous R)
    (hL : ∃ L : Set.range R → X, Continuous L ∧ ∀ x, L ⟨R x, ⟨x, rfl⟩⟩ = x)
    (y : coreSet R) : R ((coreHomeomorph hR hL).symm y : X) = y.1 := by
  rw [← coe_coreHomeomorph hR hL ((coreHomeomorph hR hL).symm y),
    (coreHomeomorph hR hL).apply_symm_apply]

/-- Domain partition and core homeomorphism lemma for a contraction with continuous left inverse
on its range. -/
theorem lemma_domain_of_contraction {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {R : X → X} (hR : IsContraction R)
    (hL : ∃ L : Set.range R → X, Continuous L ∧ ∀ x, L ⟨R x, ⟨x, rfl⟩⟩ = x) :
    coreSet R ∪ wanderingSet R = Set.univ ∧
    (∀ n : ℕ, Disjoint (coreSet R) (R^[n] '' complRange R)) ∧
    Pairwise (fun m n : ℕ ↦ Disjoint (R^[m] '' complRange R) (R^[n] '' complRange R)) ∧
    (∀ n : ℕ, R^[n] '' complRange R = Set.range (R^[n]) \ Set.range (R^[n + 1])) ∧
    (∃ e : coreSet R ≃ₜ coreSet R, ∀ x : coreSet R, (e x : X) = R x.1) ∧
    hR.fixedPoint ∈ coreSet R := by
  obtain ⟨L, _, hLR⟩ := hL
  have hRinj : Function.Injective R := fun x y hxy ↦ by
    have h1 := congrArg L (Subtype.ext hxy : (⟨R x, ⟨x, rfl⟩⟩ : Set.range R) = ⟨R y, ⟨y, rfl⟩⟩)
    rwa [hLR, hLR] at h1
  exact ⟨coreSet_union_wanderingSet R, disjoint_coreSet_iter_complRange R,
    pairwise_disjoint_iter_complRange hRinj, iter_complRange_eq_range_sdiff hRinj,
    ⟨coreHomeomorph hR.continuous ⟨L, ‹_›, hLR⟩, coe_coreHomeomorph hR.continuous ⟨L, ‹_›, hLR⟩⟩,
    fixedPoint_mem_coreSet hR hRinj⟩

/-- Domain partition and core homeomorphism lemma on $\mathbb{Z}_p$ for any left-invertible
contraction $R : \mathbb{Z}_p \to \mathbb{Z}_p$, without assuming continuity of the left inverse:
continuity of $R$ on compact $\mathbb{Z}_p$ automatically promotes $R$ to a homeomorphism onto its
range. -/
theorem lemma_domain_of_contraction_padicInt {p : ℕ} [Fact p.Prime] {R : ℤ_[p] → ℤ_[p]}
    (hR : IsContraction R) (hL : ∃ L : ℤ_[p] → ℤ_[p], L ∘ R = id) :
    coreSet R ∪ wanderingSet R = Set.univ ∧
    (∀ n : ℕ, Disjoint (coreSet R) (R^[n] '' complRange R)) ∧
    Pairwise (fun m n : ℕ ↦ Disjoint (R^[m] '' complRange R) (R^[n] '' complRange R)) ∧
    (∀ n : ℕ, R^[n] '' complRange R = Set.range (R^[n]) \ Set.range (R^[n + 1])) ∧
    (∃ e : coreSet R ≃ₜ coreSet R, ∀ x : coreSet R, (e x : ℤ_[p]) = R x.1) ∧
    hR.fixedPoint ∈ coreSet R := by
  obtain ⟨L, hLR⟩ := hL
  have hRinj : Function.Injective R := fun x y hxy ↦ by
    have h := congrFun hLR x; have h' := congrFun hLR y
    simp only [Function.comp_apply, id_eq] at h h'
    rw [← h, ← h', hxy]
  let e : ℤ_[p] ≃ Set.range R := Equiv.ofInjective R hRinj
  have he_cont : Continuous e := hR.continuous.subtype_mk _
  let f : ℤ_[p] ≃ₜ Set.range R := he_cont.homeoOfEquivCompactToT2
  exact lemma_domain_of_contraction hR ⟨f.symm, f.continuous_symm, fun x ↦ f.symm_apply_apply x⟩

private lemma factor2_eq (m : ℕ) (hm : 0 < m) : ∃ n k : ℕ, m = 2 ^ n * (2 * k + 1) := by
  let n := m.factorization 2; let q := m / 2 ^ n
  have hmul : 2 ^ n * q = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hmul; omega
  have h2ndvd : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  refine ⟨n, q / 2, hmul.symm.trans (congrArg (2 ^ n * ·) (by omega))⟩

private lemma factor2_unique {n₁ k₁ n₂ k₂ : ℕ}
    (h : 2 ^ n₁ * (2 * k₁ + 1) = 2 ^ n₂ * (2 * k₂ + 1)) : n₁ = n₂ ∧ k₁ = k₂ := by
  have hfac : ∀ n k : ℕ, (2 ^ n * (2 * k + 1)).factorization 2 = n := fun n k ↦ by
    rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (by omega), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1), add_zero]
  have hn : n₁ = n₂ := by rw [← hfac n₁ k₁, h, hfac n₂ k₂]
  subst hn; exact ⟨rfl, by have := Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) h; omega⟩

private noncomputable def counterExR (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  let _ := Classical.propDecidable
  if x = 0 then 0
  else if hx : 0 ≤ x.valuation then (p : ℚ_[p]) ^ (x.valuation.toNat + 1) * x
  else
    let m := (-x.valuation).toNat
    have hm : 0 < m := Int.lt_toNat.mpr (Int.neg_pos.mpr (not_le.mp hx))
    let n := (factor2_eq m hm).choose; let k := (factor2_eq m hm).choose_spec.choose
    if k = 0 then (p : ℚ_[p]) ^ (2 * n + 2 + m) * x else (p : ℚ_[p]) ^ (2 ^ n * 2) * x

private lemma counterExR_zero (p : ℕ) [Fact p.Prime] : counterExR p 0 = 0 := by
  classical
  dsimp only [counterExR]; exact ite_eq_left rfl

private lemma counterExR_apply_nonneg {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (hx0 : 0 ≤ x.valuation) : counterExR p x = (p : ℚ_[p]) ^ (x.valuation.toNat + 1) * x := by
  classical
  dsimp only [counterExR]; rw [ite_eq_right hx, dite_eq_left hx0]

private lemma counterExR_apply_spec {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (hxneg : x.valuation < 0) {n k : ℕ} (hfac : (-x.valuation).toNat = 2 ^ n * (2 * k + 1)) :
    counterExR p x = if k = 0 then (p : ℚ_[p]) ^ (2 * n + 2 + (-x.valuation).toNat) * x
      else (p : ℚ_[p]) ^ (2 ^ n * 2) * x := by
  classical
  dsimp only [counterExR]; rw [ite_eq_right hx, dite_eq_right (not_le.mpr hxneg)]
  obtain ⟨hn, hk⟩ := factor2_unique ((factor2_eq (-x.valuation).toNat
    (by omega : 0 < (-x.valuation).toNat)).choose_spec.choose_spec.symm.trans hfac)
  rw [hk, hn]; convert rfl

private lemma counterExR_ne_zero {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    counterExR p x ≠ 0 := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  by_cases hnonneg : 0 ≤ x.valuation
  · rw [counterExR_apply_nonneg hx hnonneg]; exact mul_ne_zero (pow_ne_zero _ hpq) hx
  · obtain ⟨n, k, hfac⟩ := factor2_eq (-x.valuation).toNat (by omega)
    rw [counterExR_apply_spec hx (not_le.mp hnonneg) hfac]
    rcases eq_or_ne k 0 with rfl | hk0 <;>
      [rw [ite_eq_left rfl]; rw [ite_eq_right hk0]] <;> exact mul_ne_zero (pow_ne_zero _ hpq) hx

private lemma padic_val_p_pow_mul {p : ℕ} [hp : Fact p.Prime] (m : ℕ) {z : ℚ_[p]} (hz : z ≠ 0) :
    ((p : ℚ_[p]) ^ m * z).valuation = m + z.valuation := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [Padic.valuation_mul (pow_ne_zero _ hpq) hz, Padic.valuation_pow (p : ℚ_[p]),
    Padic.valuation_p, mul_one]

private lemma counterExR_val_spec {p : ℕ} [hp : Fact p.Prime] {z : ℚ_[p]} (hz : z ≠ 0) :
    (0 ≤ z.valuation ∧ (counterExR p z).valuation = 2 * z.valuation + 1) ∨
    (z.valuation < 0 ∧ ∃ n k, (-z.valuation).toNat = 2 ^ n * (2 * k + 1) ∧
      ((k = 0 ∧ (counterExR p z).valuation = ((2 * n + 2 : ℕ) : ℤ)) ∨
       (k ≠ 0 ∧ (counterExR p z).valuation = -((2 ^ n * (2 * (k - 1) + 1) : ℕ) : ℤ)))) := by
  by_cases hz0 : 0 ≤ z.valuation
  · refine Or.inl ⟨hz0, ?_⟩
    rw [counterExR_apply_nonneg hz hz0, padic_val_p_pow_mul _ hz]; omega
  · obtain ⟨n, k, hfac⟩ := factor2_eq (-z.valuation).toNat (by omega)
    refine Or.inr ⟨not_le.mp hz0, n, k, hfac, ?_⟩
    rw [counterExR_apply_spec hz (not_le.mp hz0) hfac]
    rcases eq_or_ne k 0 with rfl | hk0
    · left; refine ⟨rfl, ?_⟩; rw [ite_eq_left rfl, padic_val_p_pow_mul _ hz]; omega
    · right; refine ⟨hk0, ?_⟩; rw [ite_eq_right hk0, padic_val_p_pow_mul _ hz]
      have h1 : 2 ^ n * (2 * k + 1) = 2 ^ n * 2 + 2 ^ n * (2 * (k - 1) + 1) := by
        rw [← mul_add]; congr 1; omega
      omega

private lemma counterExR_val_gt {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    x.valuation < (counterExR p x).valuation := by
  rcases counterExR_val_spec hx with ⟨hx0, hv⟩ | ⟨hxneg, n, k, hfac, ⟨rfl, hv⟩ | ⟨hk0, hv⟩⟩ <;>
    try omega
  have := Nat.mul_lt_mul_of_pos_left (by omega : 2 * (k - 1) + 1 < 2 * k + 1) (pow_pos two_pos n)
  omega

private lemma counterExR_norm_le {p : ℕ} [hp : Fact p.Prime] (x : ℚ_[p]) :
    ‖counterExR p x‖ ≤ (p : ℝ)⁻¹ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [counterExR_zero]
  · have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
    rw [Padic.norm_eq_zpow_neg_valuation (counterExR_ne_zero hx),
      Padic.norm_eq_zpow_neg_valuation hx, ← zpow_neg_one,
      ← zpow_add₀ (zero_lt_one.trans hp_gt).ne', zpow_le_zpow_iff_right₀ hp_gt]
    have := counterExR_val_gt hx; omega

private lemma counterExR_isContraction (p : ℕ) [hp : Fact p.Prime] :
    IsContraction (counterExR p) := by
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  refine isContraction_iff.mpr ⟨(p : ℝ)⁻¹, by positivity, inv_lt_one_of_one_lt₀ hp_gt, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rcases lt_trichotomy ‖x‖ ‖y‖ with hlt | heq | hgt
    · rw [show ‖x - y‖ = ‖y‖ by rw [norm_sub_rev, sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hlt.ne'), norm_neg,
        max_eq_left hlt.le], sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((counterExR_norm_le x).trans
        (mul_le_mul_of_nonneg_left hlt.le (by positivity))) (by simpa using counterExR_norm_le y))
    · have hx0 : x ≠ 0 := fun h ↦ hxy (h ▸ (norm_eq_zero.mp (by simpa [h] using heq.symm)).symm)
      have hy0 : y ≠ 0 := fun h ↦ hx0 (norm_eq_zero.mp (by simpa [h] using heq))
      have hveq : x.valuation = y.valuation := by
        have := heq; rw [Padic.norm_eq_zpow_neg_valuation hx0,
          Padic.norm_eq_zpow_neg_valuation hy0, zpow_right_inj₀ (by positivity) hp_gt.ne'] at this
        omega
      have hmul_le : ∀ {m : ℕ} (hm : 1 ≤ m), ‖(p : ℚ_[p]) ^ m * (x - y)‖ ≤ (p : ℝ)⁻¹ * ‖x - y‖ :=
        fun {m} hm ↦ by
          rw [norm_mul, Padic.norm_p_pow]; exact mul_le_mul_of_nonneg_right
            (by rw [← zpow_neg_one, zpow_le_zpow_iff_right₀ hp_gt]; omega) (norm_nonneg _)
      by_cases hnonneg : 0 ≤ x.valuation
      · rw [counterExR_apply_nonneg hx0 hnonneg, counterExR_apply_nonneg hy0 (hveq ▸ hnonneg),
          hveq, ← mul_sub]; exact hmul_le (by omega)
      · have hxneg : x.valuation < 0 := not_le.mp hnonneg
        obtain ⟨n, k, hfac⟩ := factor2_eq (-x.valuation).toNat (by omega)
        rw [counterExR_apply_spec hx0 hxneg hfac,
          counterExR_apply_spec hy0 (hveq ▸ hxneg) (hveq ▸ hfac), ← hveq]
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_sub]; exact hmul_le (by omega)
        · rw [ite_eq_right hk0, ite_eq_right hk0, ← mul_sub]
          have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow; exact hmul_le (by omega)
    · rw [show ‖x - y‖ = ‖x‖ by rw [sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hgt.ne'), norm_neg,
        max_eq_left hgt.le], sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (counterExR_norm_le x)
        (by rw [norm_neg]; exact (counterExR_norm_le y).trans (mul_le_mul_of_nonneg_left
          hgt.le (by positivity))))

private lemma counterExR_injective (p : ℕ) [hp : Fact p.Prime] :
    Function.Injective (counterExR p) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  intro x y hxy
  rcases eq_or_ne x 0 with rfl | hx0
  · by_contra hy0; exact counterExR_ne_zero (Ne.symm hy0) (hxy.symm.trans (counterExR_zero p))
  · rcases eq_or_ne y 0 with rfl | hy0
    · exact absurd (hxy.trans (counterExR_zero p)) (counterExR_ne_zero hx0)
    · have hveq := congrArg Padic.valuation hxy
      rcases counterExR_val_spec hx0 with ⟨hxn, hvx⟩ | ⟨hxneg, nx, kx, hfacx, hx_c⟩ <;>
        rcases counterExR_val_spec hy0 with ⟨hyn, hvy⟩ | ⟨hyneg, ny, ky, hfacy, hy_c⟩
      · rw [counterExR_apply_nonneg hx0 hxn, counterExR_apply_nonneg hy0 hyn,
          (by omega : x.valuation = y.valuation)] at hxy
        exact mul_left_cancel₀ (pow_ne_zero _ hpq) hxy
      · rcases hy_c with ⟨rfl, hvy⟩ | ⟨hky0, hvy⟩
        · omega
        · have := Nat.mul_pos (pow_pos two_pos ny) (by omega : 0 < 2 * (ky - 1) + 1); omega
      · rcases hx_c with ⟨rfl, hvx⟩ | ⟨hkx0, hvx⟩
        · omega
        · have := Nat.mul_pos (pow_pos two_pos nx) (by omega : 0 < 2 * (kx - 1) + 1); omega
      · rcases hx_c with ⟨rfl, hvx⟩ | ⟨hkx0, hvx⟩ <;> rcases hy_c with ⟨rfl, hvy⟩ | ⟨hky0, hvy⟩
        · have hnx : nx = ny := by omega
          rw [counterExR_apply_spec hx0 hxneg hfacx, counterExR_apply_spec hy0 hyneg hfacy,
            ite_eq_left rfl, ite_eq_left rfl, hnx,
            show (-x.valuation).toNat = 2 ^ ny by rw [hfacx, hnx]; ring,
            show (-y.valuation).toNat = 2 ^ ny by rw [hfacy]; ring] at hxy
          exact mul_left_cancel₀ (pow_ne_zero _ hpq) hxy
        · have := Nat.mul_pos (pow_pos two_pos ny) (by omega : 0 < 2 * (ky - 1) + 1); omega
        · have := Nat.mul_pos (pow_pos two_pos nx) (by omega : 0 < 2 * (kx - 1) + 1); omega
        · obtain ⟨hn, -⟩ := factor2_unique (show 2 ^ nx * (2 * (kx - 1) + 1) =
            2 ^ ny * (2 * (ky - 1) + 1) by omega)
          rw [counterExR_apply_spec hx0 hxneg hfacx, counterExR_apply_spec hy0 hyneg hfacy,
            ite_eq_right hkx0, ite_eq_right hky0, hn] at hxy
          exact mul_left_cancel₀ (pow_ne_zero _ hpq) hxy

private lemma padic_inv_pow_val {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ((p : ℚ_[p])⁻¹ ^ m).valuation = -(m : ℤ) := by
  rw [Padic.valuation_pow ((p : ℚ_[p])⁻¹), Padic.valuation_inv, Padic.valuation_p]; ring

private lemma counterExR_step_base {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    counterExR p ((p : ℚ_[p])⁻¹ ^ (2 ^ n)) = (p : ℚ_[p]) ^ (2 * n + 2) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval := padic_inv_pow_val (p := p) (2 ^ n); have h2n : 0 < 2 ^ n := pow_pos two_pos _
  rw [counterExR_apply_spec (n := n) (k := 0) (pow_ne_zero _ (inv_ne_zero hpq)) (by omega)
    (by rw [hval, neg_neg, Int.toNat_natCast]; ring), ite_eq_left rfl,
    show (-((p : ℚ_[p])⁻¹ ^ (2 ^ n)).valuation).toNat = 2 ^ n by rw [hval]; omega,
    inv_pow, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpq), mul_one]

private lemma counterExR_step_shift {p : ℕ} [hp : Fact p.Prime] (n k : ℕ) :
    counterExR p ((p : ℚ_[p])⁻¹ ^ (2 ^ n * (2 * (k + 1) + 1))) =
      (p : ℚ_[p])⁻¹ ^ (2 ^ n * (2 * k + 1)) := by
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hval := padic_inv_pow_val (p := p) (2 ^ n * (2 * (k + 1) + 1))
  have hpos : 0 < 2 ^ n * (2 * (k + 1) + 1) := Nat.mul_pos (pow_pos two_pos _) (by omega)
  rw [counterExR_apply_spec (n := n) (k := k + 1) (pow_ne_zero _ (inv_ne_zero hpq)) (by omega)
    (by rw [hval, neg_neg, Int.toNat_natCast]), ite_eq_right (Nat.succ_ne_zero k), inv_pow, inv_pow,
    show 2 ^ n * (2 * (k + 1) + 1) = 2 ^ n * 2 + 2 ^ n * (2 * k + 1) by ring,
    pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpq), one_mul]

private lemma counterExR_iter_pre {p : ℕ} [hp : Fact p.Prime] (n m : ℕ) :
    (counterExR p)^[m] ((p : ℚ_[p])⁻¹ ^ (2 ^ n * (2 * m + 1))) = (p : ℚ_[p])⁻¹ ^ (2 ^ n) := by
  induction m with | zero => simp | succ m ih =>
    rw [Function.iterate_succ_apply, counterExR_step_shift n m, ih]

/-- Counterexample on $\mathbb{Q}_p$ showing that a left-invertible contraction $R$ need not
restrict to a homeomorphism $R : B_R \to B_R$ when continuity of $L : R(\mathbb{Q}_p) \to
\mathbb{Q}_p$ is omitted: $R(p^{-2^n}) = p^{2n+2} \to 0 = R(0)$ inside $B_R$, whereas
$\|p^{-2^n}\|_p = p^{2^n} \to \infty$. -/
theorem not_homeo_coreSet_lemma_domain_of_contraction_padic (p : ℕ) [hp : Fact p.Prime] :
    ∃ R : ℚ_[p] → ℚ_[p], IsContraction R ∧ (∃ L : ℚ_[p] → ℚ_[p], L ∘ R = id) ∧
      ¬ ∃ e : coreSet R ≃ₜ coreSet R, ∀ x : coreSet R, (e x : ℚ_[p]) = R x.1 := by
  refine ⟨counterExR p, counterExR_isContraction p,
    ⟨Function.invFun (counterExR p), funext (Function.leftInverse_invFun (counterExR_injective p))⟩,
    ?_⟩
  rintro ⟨e, he⟩
  have hmem_base : ∀ n : ℕ, (p : ℚ_[p])⁻¹ ^ (2 ^ n) ∈ coreSet (counterExR p) := fun n ↦ by
    rw [coreSet_eq_iInter_range (counterExR_injective p), Set.mem_iInter]
    exact fun m ↦ ⟨(p : ℚ_[p])⁻¹ ^ (2 ^ n * (2 * m + 1)), counterExR_iter_pre n m⟩
  let seq : ℕ → coreSet (counterExR p) := fun n ↦ ⟨(p : ℚ_[p]) ^ (2 * n + 2), by
    rw [← counterExR_step_base n, ← he ⟨(p : ℚ_[p])⁻¹ ^ (2 ^ n), hmem_base n⟩]
    exact (e ⟨(p : ℚ_[p])⁻¹ ^ (2 ^ n), hmem_base n⟩).2⟩
  let z₀ : coreSet (counterExR p) := ⟨0, by
    rw [coreSet_eq_iInter_range (counterExR_injective p), Set.mem_iInter]
    exact fun n ↦ ⟨0, Function.IsFixedPt.iterate (counterExR_zero p) n⟩⟩
  have hseq_tend : Tendsto seq atTop (nhds z₀) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]; intro ε hε
    have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp_gt)
    refine ⟨N, fun n hn ↦ ?_⟩; change dist ((p : ℚ_[p]) ^ (2 * n + 2)) 0 < ε
    rw [dist_zero_right, norm_pow, Padic.norm_p]
    exact (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt).le
      (by omega : N ≤ 2 * n + 2)).trans_lt hN
  have he0 : e z₀ = z₀ := Subtype.ext (by rw [he z₀]; exact counterExR_zero p)
  have hsymm0 : e.symm z₀ = z₀ := by conv_lhs => rw [← he0]; rw [e.symm_apply_apply]
  have hsymm_tend : Tendsto (fun n ↦ (e.symm (seq n) : ℚ_[p])) atTop (nhds 0) :=
    (continuous_subtype_val.tendsto z₀).comp
      (hsymm0 ▸ (e.continuous_symm.tendsto z₀).comp hseq_tend)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsymm_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  have hball : dist (e.symm (seq N) : ℚ_[p]) 0 < 1 := hN N le_rfl
  have heq : (e.symm (seq N) : ℚ_[p]) = (p : ℚ_[p])⁻¹ ^ (2 ^ N) := by
    apply counterExR_injective p
    rw [← he (e.symm (seq N)), e.apply_symm_apply, counterExR_step_base N]
  rw [dist_zero_right, heq, norm_pow, norm_inv, Padic.norm_p, inv_inv] at hball
  have hge : (1 : ℝ) ≤ (p : ℝ) ^ (2 ^ N) := one_le_pow₀ (Nat.one_le_cast.mpr hp.out.one_lt.le)
  linarith

end DomainOfContraction

/-! ### Conjugation engine for Theorem `Theor3_Contractions in p-adics` -/

section ConjugationEngine

private lemma exists_continuous_left_inv_of_biLipschitz {X : Type*} [NormedAddCommGroup X]
    {c₁ c₂ : ℝ} {R : X → X} (hR : IsBiLipschitzContraction c₁ c₂ R) :
    ∃ L : Set.range R → X, Continuous L ∧ ∀ x, L ⟨R x, ⟨x, rfl⟩⟩ = x := by
  classical
  obtain ⟨hc₁, _, _, hlip⟩ := isBiLipschitzContraction_iff.mp hR
  let L : Set.range R → X := fun y ↦ y.2.choose
  have hRL : ∀ y : Set.range R, R (L y) = y.1 := fun y ↦ y.2.choose_spec
  refine ⟨L, (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c₁⁻¹) fun y₁ y₂ ↦ ?_).continuous,
    fun x ↦ hR.injective (hRL ⟨R x, ⟨x, rfl⟩⟩)⟩
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc₁.le), dist_eq_norm, Subtype.dist_eq, dist_eq_norm,
    ← hRL y₁, ← hRL y₂]
  exact (le_inv_mul_iff₀ hc₁).mpr (hlip (L y₁) (L y₂)).1

private noncomputable def coreHomeo {X : Type*} [NormedAddCommGroup X] {c₁ c₂ : ℝ} {T : X → X}
    (hT : IsBiLipschitzContraction c₁ c₂ T) : coreSet T ≃ₜ coreSet T :=
  coreHomeomorph hT.continuous (exists_continuous_left_inv_of_biLipschitz hT)

private noncomputable def orb {X : Type*} [NormedAddCommGroup X] {c₁ c₂ : ℝ} {T : X → X}
    (hT : IsBiLipschitzContraction c₁ c₂ T) (x : coreSet T) (n : ℤ) : X :=
  (((coreHomeo hT).toEquiv ^ n) x : X)

private lemma orb_add_one {X : Type*} [NormedAddCommGroup X] {c₁ c₂ : ℝ} {T : X → X}
    (hT : IsBiLipschitzContraction c₁ c₂ T) (x : coreSet T) (n : ℤ) :
    orb hT x (n + 1) = T (orb hT x n) := by
  dsimp only [orb]; rw [add_comm n 1, zpow_one_add, Equiv.Perm.mul_apply]
  exact coe_coreHomeomorph hT.continuous _ _

private lemma orb_step {X : Type*} [NormedAddCommGroup X] {c₁ c₂ : ℝ} {T : X → X}
    (hT : IsBiLipschitzContraction c₁ c₂ T) (x : coreSet T) (n : ℤ) :
    T (orb hT x (n - 1)) = orb hT x n := by
  simpa [sub_add_cancel] using (orb_add_one hT x (n - 1)).symm

private lemma iterate_orb_neg {X : Type*} [NormedAddCommGroup X] {c₁ c₂ : ℝ} {T : X → X}
    (hT : IsBiLipschitzContraction c₁ c₂ T) (x : coreSet T) (k : ℕ) :
    T^[k] (orb hT x (-(k : ℤ))) = x.1 := by
  induction k generalizing x with
  | zero => simp [orb]
  | succ k ih =>
    rw [Function.iterate_succ_apply, Nat.cast_succ, neg_add, ← sub_eq_add_neg,
      orb_step hT x (-(k : ℤ))]; exact ih x

section CoreSeq
variable {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [CompleteSpace X]
variable {c₁ c₂ δ : ℝ} {R T : X → X}

private lemma existsUnique_zSeq (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (_hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) :
    ∃! z : lp (fun _ : ℤ ↦ X) ∞, ∀ n : ℤ, R (orb hT x (n - 1) + z (n - 1)) = orb hT x n + z n := by
  obtain ⟨hc₁, hc₁₂, hc₂, hRlip⟩ := isBiLipschitzContraction_iff.mp hR
  have hc₂0 : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le
  let W : lp (fun _ : ℤ ↦ X) ∞ → lp (fun _ : ℤ ↦ X) ∞ := fun u ↦
    lpInftyMk (fun n : ℤ ↦ R (orb hT x (n - 1) + u (n - 1)) - orb hT x n)
      ⟨max (c₂ * ‖u‖) δ, fun n ↦ by
        rw [← orb_step hT x n, show R (orb hT x (n - 1) + u (n - 1)) - T (orb hT x (n - 1)) =
          (R (orb hT x (n - 1) + u (n - 1)) - R (orb hT x (n - 1))) +
            (R (orb hT x (n - 1)) - T (orb hT x (n - 1))) by abel]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max
          ((hRlip (orb hT x (n - 1) + u (n - 1)) (orb hT x (n - 1))).2.trans (by
            simpa [add_sub_cancel_left] using
              mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero u (n - 1))
                hc₂0)) (by rw [norm_sub_rev]; exact hdist _))⟩
  have hW : ∀ u v : lp (fun _ : ℤ ↦ X) ∞, ∀ n : ℤ, ‖W u n - W v n‖ ≤ c₂ * ‖u - v‖ := fun u v n ↦ by
    dsimp only [W]; rw [lpInftyMk_apply, lpInftyMk_apply,
      show (R (orb hT x (n - 1) + u (n - 1)) - orb hT x n) -
          (R (orb hT x (n - 1) + v (n - 1)) - orb hT x n) =
        R (orb hT x (n - 1) + u (n - 1)) - R (orb hT x (n - 1) + v (n - 1)) by abel]
    exact (hRlip (orb hT x (n - 1) + u (n - 1)) (orb hT x (n - 1) + v (n - 1))).2.trans (by
      simpa [add_sub_add_left_eq_sub] using
        mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero (u - v) (n - 1)) hc₂0)
  obtain ⟨z, hz, hz_uniq⟩ := exists_unique_lp_infty_fixedPoint hc₂0 hc₂ hW
  have hfix : ∀ u : lp (fun _ : ℤ ↦ X) ∞,
      W u = u ↔ ∀ n : ℤ, R (orb hT x (n - 1) + u (n - 1)) = orb hT x n + u n := fun u ↦
    ⟨fun h n ↦ eq_add_of_sub_eq' (by simpa [W] using congrArg (fun w : lp _ ∞ ↦ w n) h),
      fun h ↦ by ext n; dsimp only [W]; rw [lpInftyMk_apply, h n, add_sub_cancel_left]⟩
  exact ⟨z, (hfix z).mp hz, fun u hu ↦ hz_uniq u ((hfix u).mpr hu)⟩

private noncomputable def zSeq (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) : lp (fun _ : ℤ ↦ X) ∞ := (existsUnique_zSeq hR hT hδ0 hdist x).choose

private noncomputable def zAt (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) (n : ℤ) : X := zSeq hR hT hδ0 hdist x n

private lemma zAt_eq (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) (n : ℤ) :
    R (orb hT x (n - 1) + zAt hR hT hδ0 hdist x (n - 1)) =
      orb hT x n + zAt hR hT hδ0 hdist x n := (existsUnique_zSeq hR hT hδ0 hdist x).choose_spec.1 n

private lemma norm_zAt_le (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) (n : ℤ) : ‖zAt hR hT hδ0 hdist x n‖ ≤ δ := by
  obtain ⟨hc₁, hc₁₂, hc₂, hRlip⟩ := isBiLipschitzContraction_iff.mp hR
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ n).trans
    (lp_infty_norm_le_of_forall_le_max (hc₁.trans_le hc₁₂).le hc₂ hδ0 (σ := fun m ↦ m - 1)
      fun m ↦ ?_)
  have hdiff : zAt hR hT hδ0 hdist x m = (R (orb hT x (m - 1) + zAt hR hT hδ0 hdist x (m - 1)) -
      R (orb hT x (m - 1))) + (R (orb hT x (m - 1)) - T (orb hT x (m - 1))) := by
    rw [orb_step hT x m, ← sub_eq_iff_eq_add'.mpr (zAt_eq hR hT hδ0 hdist x m)]; abel
  change ‖zAt hR hT hδ0 hdist x m‖ ≤ _; rw [hdiff]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_
    (by rw [norm_sub_rev]; exact hdist _))
  simpa [zAt, add_sub_cancel_left] using
    (hRlip (orb hT x (m - 1) + zAt hR hT hδ0 hdist x (m - 1)) (orb hT x (m - 1))).2

private noncomputable def conjCore (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) : X := x.1 + zAt hR hT hδ0 hdist x 0

private lemma conjCore_mem (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) : conjCore hR hT hδ0 hdist x ∈ coreSet R := by
  rw [coreSet_eq_iInter_range hR.injective, Set.mem_iInter]; intro k
  refine ⟨orb hT x (-(k : ℤ)) + zAt hR hT hδ0 hdist x (-(k : ℤ)), ?_⟩
  induction k with | zero => simp [conjCore, orb] | succ k ih =>
    rw [Function.iterate_succ_apply, Nat.cast_succ, neg_add, ← sub_eq_add_neg,
      zAt_eq hR hT hδ0 hdist x (-(k : ℤ))]; exact ih

private lemma conjCore_conj (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) :
    R (conjCore hR hT hδ0 hdist x) = conjCore hR hT hδ0 hdist (coreHomeo hT x) := by
  let z' : lp (fun _ : ℤ ↦ X) ∞ := lpInftyMk (fun m ↦ zAt hR hT hδ0 hdist x (m + 1))
    ⟨δ, fun m ↦ norm_zAt_le hR hT hδ0 hdist x (m + 1)⟩
  have hz' := (existsUnique_zSeq hR hT hδ0 hdist (coreHomeo hT x)).choose_spec.2 z' fun m ↦ by
    have horb_s : ∀ k : ℤ, orb hT (coreHomeo hT x) k = orb hT x (k + 1) := fun k ↦ by
      dsimp only [orb]; change (((coreHomeo hT).toEquiv ^ k)
        (((coreHomeo hT).toEquiv ^ (1 : ℤ)) x) : X) = _; rw [← Equiv.Perm.mul_apply, ← zpow_add]
    dsimp only [z']; rw [lpInftyMk_apply, lpInftyMk_apply, horb_s, horb_s, sub_add_cancel]
    simpa only [add_sub_cancel_right] using zAt_eq hR hT hδ0 hdist x (m + 1)
  have hshift : zAt hR hT hδ0 hdist (coreHomeo hT x) 0 = zAt hR hT hδ0 hdist x 1 := by
    simpa [zAt, zSeq, z'] using congrArg (fun w : lp (fun _ : ℤ ↦ X) ∞ ↦ w 0) hz'.symm
  dsimp only [conjCore]; have h0 : orb hT x 0 = x.1 := by simp [orb]
  have h1 := zAt_eq hR hT hδ0 hdist x 1; rw [sub_self, h0] at h1
  rw [h1, ← zero_add (1 : ℤ), orb_add_one hT x 0, h0, hshift]
  exact congrArg (· + zAt hR hT hδ0 hdist x 1) (coe_coreHomeomorph hT.continuous _ x).symm

private noncomputable def conjFun (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : X) : X := by
  classical
  exact if hx : x ∈ wanderingSet T then
    R^[(mem_wanderingSet_iff.mp hx).choose] (mem_wanderingSet_iff.mp hx).choose_spec.choose
  else conjCore hR hT hδ0 hdist ⟨x, hx⟩

private lemma conjFun_apply_iterate (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    {n : ℕ} {v : X} (hv : v ∈ complRange T) : conjFun hR hT hδ0 hdist (T^[n] v) = R^[n] v := by
  classical
  have hx : T^[n] v ∈ wanderingSet T := mem_wanderingSet_iff.mpr ⟨n, v, hv, rfl⟩
  dsimp only [conjFun]; rw [dite_eq_left hx]
  let n' := (mem_wanderingSet_iff.mp hx).choose
  let v' := (mem_wanderingSet_iff.mp hx).choose_spec.choose
  have hspec := (mem_wanderingSet_iff.mp hx).choose_spec.choose_spec
  have hn : n' = n := by
    by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_iter_complRange hT.injective hne)
      ⟨v', hspec.1, rfl⟩ ⟨v, hv, hspec.2.symm⟩
  have hv_eq : v' = v :=
    hT.injective.iterate n' (hspec.2.trans (congrArg (fun k ↦ T^[k] v) hn.symm))
  change R^[n'] v' = R^[n] v; rw [hn, hv_eq]

private lemma conjFun_of_mem_coreSet (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    {x : X} (hx : x ∈ coreSet T) :
    conjFun hR hT hδ0 hdist x = conjCore hR hT hδ0 hdist ⟨x, hx⟩ := by
  classical
  exact dite_eq_right (show x ∉ wanderingSet T from hx)

private lemma conjFun_inv (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (hdist' : ∀ y, ‖R y - T y‖ ≤ δ) (hreg : Set.range T = Set.range R) (x : X) :
    conjFun hT hR hδ0 hdist' (conjFun hR hT hδ0 hdist x) = x := by
  by_cases hx : x ∈ wanderingSet T
  · obtain ⟨n, v, hv, rfl⟩ := mem_wanderingSet_iff.mp hx
    rw [conjFun_apply_iterate hR hT hδ0 hdist hv,
      conjFun_apply_iterate hT hR hδ0 hdist' (by rw [mem_complRange_iff, ← hreg]; exact hv)]
  · rw [conjFun_of_mem_coreSet hR hT hδ0 hdist hx,
      conjFun_of_mem_coreSet hT hR hδ0 hdist' (conjCore_mem hR hT hδ0 hdist ⟨x, hx⟩)]
    let y : coreSet R := ⟨conjCore hR hT hδ0 hdist ⟨x, hx⟩, conjCore_mem hR hT hδ0 hdist ⟨x, hx⟩⟩
    have horb : ∀ n : ℤ, orb hR y n = orb hT ⟨x, hx⟩ n + zAt hR hT hδ0 hdist ⟨x, hx⟩ n := fun n ↦ by
      rcases n with m | m
      · rw [Int.ofNat_eq_natCast]
        induction m with | zero => simp [y, conjCore, orb] | succ m ih =>
          have hz : R (orb hT ⟨x, hx⟩ m + zAt hR hT hδ0 hdist ⟨x, hx⟩ m) =
              orb hT ⟨x, hx⟩ ((m : ℤ) + 1) + zAt hR hT hδ0 hdist ⟨x, hx⟩ ((m : ℤ) + 1) := by
            simpa only [add_sub_cancel_right] using zAt_eq hR hT hδ0 hdist ⟨x, hx⟩ ((m : ℤ) + 1)
          rw [Nat.cast_succ, orb_add_one hR y m, ih, hz]
      · rw [Int.negSucc_eq]
        have hneg : ∀ k : ℕ, orb hR y (-(k : ℤ)) =
            orb hT ⟨x, hx⟩ (-(k : ℤ)) + zAt hR hT hδ0 hdist ⟨x, hx⟩ (-(k : ℤ)) := fun k ↦ by
          induction k with | zero => simp [y, conjCore, orb] | succ k ih =>
            apply hR.injective; rw [Nat.cast_succ, neg_add, ← sub_eq_add_neg,
              orb_step hR y (-(k : ℤ)), ih, zAt_eq hR hT hδ0 hdist ⟨x, hx⟩ (-(k : ℤ))]
        exact hneg (m + 1)
    have hzneg := (existsUnique_zSeq hT hR hδ0 hdist' y).choose_spec.2
      (-zSeq hR hT hδ0 hdist ⟨x, hx⟩) fun n ↦ by
        have hcoe : ∀ m : ℤ, (-zSeq hR hT hδ0 hdist ⟨x, hx⟩) m =
            -zAt hR hT hδ0 hdist ⟨x, hx⟩ m := fun _ ↦ rfl
        rw [hcoe, hcoe, ← sub_eq_add_neg, ← sub_eq_add_neg, horb, horb, add_sub_cancel_right,
          add_sub_cancel_right, orb_step hT ⟨x, hx⟩ n]
    have hz0 : zAt hT hR hδ0 hdist' y 0 = -zAt hR hT hδ0 hdist ⟨x, hx⟩ 0 := by
      simpa [zAt, zSeq] using congrArg (fun w : lp (fun _ : ℤ ↦ X) ∞ ↦ w 0) hzneg.symm
    dsimp only [conjCore]; change y.1 + zAt hT hR hδ0 hdist' y 0 = x
    rw [hz0]; dsimp only [y, conjCore]; abel

private lemma conjFun_conj (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : X) : R (conjFun hR hT hδ0 hdist x) = conjFun hR hT hδ0 hdist (T x) := by
  by_cases hx : x ∈ wanderingSet T
  · obtain ⟨n, v, hv, rfl⟩ := mem_wanderingSet_iff.mp hx
    rw [conjFun_apply_iterate hR hT hδ0 hdist hv, ← Function.iterate_succ_apply' T n v,
      conjFun_apply_iterate hR hT hδ0 hdist hv, Function.iterate_succ_apply']
  · have hTx : T x ∈ coreSet T := by
      rw [← coe_coreHomeomorph hT.continuous
        (exists_continuous_left_inv_of_biLipschitz hT) ⟨x, hx⟩]
      exact (coreHomeo hT ⟨x, hx⟩).2
    rw [conjFun_of_mem_coreSet hR hT hδ0 hdist hx, conjFun_of_mem_coreSet hR hT hδ0 hdist hTx,
      show (⟨T x, hTx⟩ : coreSet T) = coreHomeo hT ⟨x, hx⟩ from
        Subtype.ext (coe_coreHomeomorph hT.continuous _ ⟨x, hx⟩).symm]
    exact conjCore_conj hR hT hδ0 hdist ⟨x, hx⟩

private lemma norm_conjFun_sub_le (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : X) : ‖conjFun hR hT hδ0 hdist x - x‖ ≤ δ := by
  by_cases hx : x ∈ wanderingSet T
  · obtain ⟨hc₁, hc₁₂, hc₂, hlip⟩ := isBiLipschitzContraction_iff.mp hR
    obtain ⟨n, v, hv, rfl⟩ := mem_wanderingSet_iff.mp hx
    rw [conjFun_apply_iterate hR hT hδ0 hdist hv]; clear hx
    induction n with | zero => simpa using hδ0 | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', show R (R^[n] v) -
        T (T^[n] v) = (R (R^[n] v) - R (T^[n] v)) + (R (T^[n] v) - T (T^[n] v)) by abel]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hlip _ _).2.trans
        ((mul_le_mul_of_nonneg_left ih (hc₁.trans_le hc₁₂).le).trans
          ((mul_le_mul_of_nonneg_right hc₂.le hδ0).trans_eq (one_mul δ))))
        (by rw [norm_sub_rev]; exact hdist _))
  · rw [conjFun_of_mem_coreSet hR hT hδ0 hdist hx]; dsimp only [conjCore]; rw [add_sub_cancel_left]
    exact norm_zAt_le hR hT hδ0 hdist ⟨x, hx⟩ 0

private lemma continuousAt_conjFun_of_mem_wanderingSet (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (hopenT : IsOpen (Set.range T)) {x : X} (hx : x ∈ wanderingSet T) :
    ContinuousAt (conjFun hR hT hδ0 hdist) x := by
  obtain ⟨hc₁, hc₁₂, _, hRlip⟩ := isBiLipschitzContraction_iff.mp hR
  obtain ⟨_, _, _, hTlip⟩ := isBiLipschitzContraction_iff.mp hT
  have hc₂pos : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨m, v, hv, rfl⟩ := mem_wanderingSet_iff.mp hx
  have hopen_iter : IsOpen (T^[m] '' complRange T) := isOpenMap_iterate
    (isOpenMap_of_isBiLipschitzContraction_isOpen_range hT hopenT) m _
    hT.isClosed_range.isOpen_compl
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.mp hopen_iter (T^[m] v) ⟨v, hv, rfl⟩
  refine ⟨min η₀ ((c₁ / c₂) ^ m * ε), lt_min hη₀ (mul_pos (pow_pos (div_pos hc₁ hc₂pos) m) hε),
    fun {x'} hx' ↦ ?_⟩
  obtain ⟨v', hv', rfl⟩ := hball (Metric.mem_ball.mpr (hx'.trans_le (min_le_left _ _)))
  rw [dist_eq_norm, conjFun_apply_iterate hR hT hδ0 hdist hv',
    conjFun_apply_iterate hR hT hδ0 hdist hv]
  have hlow : c₁ ^ m * ‖v' - v‖ < (c₁ / c₂) ^ m * ε :=
    (pow_mul_le_norm_iterate hc₁.le (fun a b ↦ (hTlip a b).1) m v' v).trans_lt
      (by simpa [dist_eq_norm] using hx'.trans_le (min_le_right _ _))
  have hsub : ‖v' - v‖ < c₂⁻¹ ^ m * ε := by
    rw [div_pow, div_eq_mul_inv, mul_comm (c₁ ^ m), mul_assoc, ← inv_pow,
      mul_comm (‖v' - v‖)] at hlow
    exact (mul_lt_mul_iff_right₀ (pow_pos hc₁ m)).mp hlow
  calc ‖R^[m] v' - R^[m] v‖ ≤ c₂ ^ m * ‖v' - v‖ :=
        norm_iterate_le_pow_mul hc₂pos.le (fun a b ↦ (hRlip a b).2) m v' v
    _ < c₂ ^ m * (c₂⁻¹ ^ m * ε) := mul_lt_mul_of_pos_left hsub (pow_pos hc₂pos m)
    _ = ε := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc₂pos.ne', one_pow, one_mul]

private lemma conjHomeo_spec (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) {ε : ℝ} (hδε : δ ≤ ε)
    (hdist : ∀ y, ‖T y - R y‖ ≤ δ) (hdist' : ∀ y, ‖R y - T y‖ ≤ δ)
    (hreg : Set.range T = Set.range R) (hc : Continuous (conjFun hR hT hδ0 hdist))
    (hc' : Continuous (conjFun hT hR hδ0 hdist')) :
    ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, R (h x) = h (T x) :=
  ⟨⟨⟨conjFun hR hT hδ0 hdist, conjFun hT hR hδ0 hdist',
      fun x ↦ conjFun_inv hR hT hδ0 hdist hdist' hreg x,
      fun y ↦ conjFun_inv hT hR hδ0 hdist' hdist hreg.symm y⟩, hc, hc'⟩,
    fun x ↦ (norm_conjFun_sub_le hR hT hδ0 hdist x).trans hδε,
    fun x ↦ conjFun_conj hR hT hδ0 hdist x⟩

end CoreSeq
end ConjugationEngine

/-! ### Strong Lipschitz structural stability on $\mathbb{Z}_p$ -/

section TheoremPadicInt

private lemma coreSet_eq_singleton_padicInt {p : ℕ} [Fact p.Prime] {c₁ c₂ : ℝ}
    {T : ℤ_[p] → ℤ_[p]} (hT : IsBiLipschitzContraction c₁ c₂ T) (x : coreSet T) :
    x.1 = hT.isContraction.fixedPoint := by
  obtain ⟨hc₁, hc₁₂, hc₂, hTlip⟩ := isBiLipschitzContraction_iff.mp hT
  have hc₂0 : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le
  have hle : ∀ k : ℕ, ‖x.1 - hT.isContraction.fixedPoint‖ ≤ c₂ ^ k := fun k ↦ by
    let u := orb hT x (-(k : ℤ))
    have hnorm_le1 : ‖u - hT.isContraction.fixedPoint‖ ≤ 1 :=
      (norm_sub_le_max u _).trans (max_le (PadicInt.norm_le_one _) (PadicInt.norm_le_one _))
    calc ‖x.1 - hT.isContraction.fixedPoint‖
        = ‖T^[k] u - T^[k] hT.isContraction.fixedPoint‖ := by
          rw [iterate_orb_neg hT x k, Function.IsFixedPt.iterate hT.isContraction.fixedPoint_spec k]
      _ ≤ c₂ ^ k * ‖u - hT.isContraction.fixedPoint‖ :=
          norm_iterate_le_pow_mul hc₂0 (fun a b ↦ (hTlip a b).2) k _ _
      _ ≤ c₂ ^ k := (mul_le_mul_of_nonneg_left hnorm_le1 (pow_nonneg hc₂0 k)).trans_eq (mul_one _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto'
    tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one hc₂0 hc₂) hle) (norm_nonneg _)))

private lemma continuous_conjFun_padicInt {p : ℕ} [Fact p.Prime] {c₁ c₂ δ : ℝ}
    {R T : ℤ_[p] → ℤ_[p]} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (hopenT : IsOpen (Set.range T)) : Continuous (conjFun hR hT hδ0 hdist) := by
  obtain ⟨hc₁, hc₁₂, hc₂, hRlip⟩ := isBiLipschitzContraction_iff.mp hR
  have hc₂0 : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ wanderingSet T
  · exact continuousAt_conjFun_of_mem_wanderingSet hR hT hδ0 hdist hopenT hx
  · have hx_eq : x = hT.isContraction.fixedPoint := coreSet_eq_singleton_padicInt hT ⟨x, hx⟩
    have hfx_eq : conjFun hR hT hδ0 hdist x = hR.isContraction.fixedPoint := by
      rw [conjFun_of_mem_coreSet hR hT hδ0 hdist hx]
      exact coreSet_eq_singleton_padicInt hR ⟨_, conjCore_mem hR hT hδ0 hdist ⟨x, hx⟩⟩
    rw [Metric.continuousAt_iff]; intro ε hε; obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc₂
    have hopen_iter : IsOpen (Set.range (T^[N])) := by
      rw [← Set.image_univ]; exact isOpenMap_iterate
        (isOpenMap_of_isBiLipschitzContraction_isOpen_range hT hopenT) N Set.univ isOpen_univ
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hopen_iter x ⟨hT.isContraction.fixedPoint, by
      rw [hx_eq]; exact Function.IsFixedPt.iterate hT.isContraction.fixedPoint_spec N⟩
    refine ⟨η, hη, fun {y} hy ↦ ?_⟩
    by_cases hyw : y ∈ wanderingSet T
    · obtain ⟨n, v, hv, rfl⟩ := mem_wanderingSet_iff.mp hyw
      have hNn : N ≤ n := by
        by_contra hlt; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (not_le.mp hlt : n + 1 ≤ N)
        rw [Nat.add_comm k n.succ, Nat.succ_eq_add_one] at hk; obtain ⟨u, hu⟩ := hball hy
        have hdiff : T^[n] v ∈ Set.range (T^[n]) \ Set.range (T^[n + 1]) := by
          rw [← iter_complRange_eq_range_sdiff hT.injective n]; exact ⟨v, hv, rfl⟩
        exact hdiff.2 ⟨T^[k] u, by rw [← Function.iterate_add_apply, ← hk, hu]⟩
      rw [dist_eq_norm, conjFun_apply_iterate hR hT hδ0 hdist hv, hfx_eq]
      have hle1 : ‖v - hR.isContraction.fixedPoint‖ ≤ 1 :=
        (norm_sub_le_max v _).trans (max_le (PadicInt.norm_le_one _) (PadicInt.norm_le_one _))
      calc ‖R^[n] v - hR.isContraction.fixedPoint‖
          = ‖R^[n] v - R^[n] hR.isContraction.fixedPoint‖ := by
            rw [Function.IsFixedPt.iterate hR.isContraction.fixedPoint_spec n]
        _ ≤ c₂ ^ n * ‖v - hR.isContraction.fixedPoint‖ :=
            norm_iterate_le_pow_mul hc₂0 (fun a b ↦ (hRlip a b).2) n _ _
        _ ≤ c₂ ^ N := ((mul_le_mul_of_nonneg_left hle1 (pow_nonneg hc₂0 n)).trans_eq
            (mul_one _)).trans (pow_le_pow_of_le_one hc₂0 hc₂.le hNn)
        _ < ε := hN
    · have heq : y = x := (coreSet_eq_singleton_padicInt hT ⟨y, hyw⟩).trans hx_eq.symm
      simpa [heq] using hε

/-- Every bi-Lipschitz contraction $R : \mathbb{Z}_p \to \mathbb{Z}_p$ with open image is
strongly Lipschitz structurally stable. -/
theorem theorem3_contractions_padicInt {p : ℕ} [Fact p.Prime] {c₁ c₂ : ℝ} {R : ℤ_[p] → ℤ_[p]}
    (hR : IsBiLipschitzContraction c₁ c₂ R) (hopen : IsOpen (Set.range R)) :
    IsStronglyLipschitzStructurallyStable R := by
  rw [isStronglyLipschitzStructurallyStable_iff]
  obtain ⟨ρ, hρpos, hρ⟩ := isRhoOpen_of_isOpen_isCompact hopen (isCompact_range hR.continuous)
  have hc₁ := (isBiLipschitzContraction_iff.mp hR).1
  intro ε hε; let δ : ℝ := min (min (ρ / 2) (c₁ / 2)) ε
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hρpos) (half_pos hc₁)) hε
  refine ⟨δ, hδ0, fun φ hφ ↦ ?_⟩; let T : ℤ_[p] → ℤ_[p] := R + φ
  have hT := isBiLipschitzContraction_add_of_isDeltaLipschitz hR
    ((min_le_left _ _).trans (min_le_right _ _)) hφ
  have hreg := range_add_eq_of_isRhoOpen hR hρ hδ0 ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_left _ _).trans (min_le_left _ _)) hφ
  have hdist : ∀ y, ‖T y - R y‖ ≤ δ := fun y ↦ by simpa [T] using (isDeltaLipschitz_iff.mp hφ).2 y
  have hdist' : ∀ y, ‖R y - T y‖ ≤ δ := fun y ↦ by rw [norm_sub_rev]; exact hdist y
  exact conjHomeo_spec hR hT hδ0.le (min_le_right _ _) hdist hdist' hreg
    (continuous_conjFun_padicInt hR hT hδ0.le hdist (hreg ▸ hopen))
    (continuous_conjFun_padicInt hT hR hδ0.le hdist' hopen)

end TheoremPadicInt

/-! ### Strong Lipschitz structural stability on $\mathbb{Q}_p$ -/

section TheoremPadic

section Claims
variable {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [CompleteSpace X]
variable {c₁ c₂ δ : ℝ} {R T : X → X}

private lemma claim3_homeomorphism_2_on_coreSet (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (x : coreSet T) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, η < ε ∧ ∀ x' : coreSet T, ‖x.1 - x'.1‖ ≤ η →
      ‖conjCore hR hT hδ0 hdist x - conjCore hR hT hδ0 hdist x'‖ ≤ ε := by
  obtain ⟨hc₁, hc₁₂, hc₂, hTlip⟩ := isBiLipschitzContraction_iff.mp hT
  have hc₂pos : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨_, _, _, hRlip⟩ := isBiLipschitzContraction_iff.mp hR
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (div_pos (half_pos hε) (lt_max_of_lt_right zero_lt_one)) hc₂
  have hkδ : c₂ ^ k * δ ≤ ε / 2 := (mul_le_mul_of_nonneg_left (le_max_left δ 1)
    (pow_nonneg hc₂pos.le k)).trans ((lt_div_iff₀ (lt_max_of_lt_right zero_lt_one)).mp hk).le
  let η : ℝ := (ε / 2) * (c₁ / c₂) ^ k
  have hη_lt : η < ε := by
    have hpow : (c₁ / c₂) ^ k ≤ 1 :=
      pow_le_one₀ (div_nonneg hc₁.le hc₂pos.le) ((div_le_one hc₂pos).mpr hc₁₂)
    calc η ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hpow (half_pos hε).le
      _ < ε := by linarith
  refine ⟨η, mul_pos (half_pos hε) (pow_pos (div_pos hc₁ hc₂pos) k), hη_lt, fun x' hx' ↦ ?_⟩
  have hrec : ∀ (k' : ℕ) (m : ℤ) (M : ℝ), 0 ≤ M →
      (∀ j : ℕ, j ≤ k' → c₂ ^ j * ‖orb hT x (m - j) - orb hT x' (m - j)‖ ≤ M) →
      c₂ ^ k' * ‖zAt hR hT hδ0 hdist x (m - k') - zAt hR hT hδ0 hdist x' (m - k')‖ ≤ M →
      ‖zAt hR hT hδ0 hdist x m - zAt hR hT hδ0 hdist x' m‖ ≤ M := by
    intro k'; induction k' with
    | zero => intro _ _ _ _ hz; simpa using hz
    | succ k' ih =>
      intro m M hM horb hz
      have hdiff : zAt hR hT hδ0 hdist x m - zAt hR hT hδ0 hdist x' m =
          (orb hT x' m - orb hT x m) + (R (orb hT x (m - 1) + zAt hR hT hδ0 hdist x (m - 1)) -
            R (orb hT x' (m - 1) + zAt hR hT hδ0 hdist x' (m - 1))) := by
        rw [← sub_eq_iff_eq_add'.mpr (zAt_eq hR hT hδ0 hdist x m),
          ← sub_eq_iff_eq_add'.mpr (zAt_eq hR hT hδ0 hdist x' m)]; abel
      have hlip_s : ‖R (orb hT x (m - 1) + zAt hR hT hδ0 hdist x (m - 1)) -
          R (orb hT x' (m - 1) + zAt hR hT hδ0 hdist x' (m - 1))‖ ≤
          max (c₂ * ‖orb hT x (m - 1) - orb hT x' (m - 1)‖)
            (c₂ * ‖zAt hR hT hδ0 hdist x (m - 1) - zAt hR hT hδ0 hdist x' (m - 1)‖) := by
        have h := (hRlip (orb hT x (m - 1) + zAt hR hT hδ0 hdist x (m - 1))
          (orb hT x' (m - 1) + zAt hR hT hδ0 hdist x' (m - 1))).2
        rw [show (orb hT x (m - 1) + zAt hR hT hδ0 hdist x (m - 1)) - (orb hT x' (m - 1) +
          zAt hR hT hδ0 hdist x' (m - 1)) = (orb hT x (m - 1) - orb hT x' (m - 1)) +
          (zAt hR hT hδ0 hdist x (m - 1) - zAt hR hT hδ0 hdist x' (m - 1)) by abel] at h
        exact h.trans ((mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _)
          hc₂pos.le).trans_eq (mul_max_of_nonneg _ _ hc₂pos.le))
      refine hdiff ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by
        rw [norm_sub_rev]; simpa using horb 0 (Nat.zero_le _)) (hlip_s.trans (max_le (by
        simpa using horb 1 (Nat.succ_le_succ (Nat.zero_le _))) ?_)))
      have hsub := ih (m - 1) (M / c₂) (div_nonneg hM hc₂pos.le) (fun j hj ↦ by
        rw [le_div_iff₀ hc₂pos, mul_comm, ← mul_assoc, ← pow_succ']
        simpa [sub_sub, Nat.cast_succ, add_comm 1 (j : ℤ)] using horb (j + 1) (by omega)) (by
        rw [le_div_iff₀ hc₂pos, mul_comm, ← mul_assoc, ← pow_succ']
        simpa [sub_sub, Nat.cast_succ, add_comm 1 (k' : ℤ)] using hz)
      exact (mul_le_mul_of_nonneg_left hsub hc₂pos.le).trans_eq (mul_div_cancel₀ M hc₂pos.ne')
  have horb_le : ∀ j : ℕ, j ≤ k → c₂ ^ j * ‖orb hT x (-(j : ℤ)) - orb hT x' (-(j : ℤ))‖ ≤
      ε / 2 := fun j hj ↦ by
    have hlow := pow_mul_le_norm_iterate hc₁.le (fun a b ↦ (hTlip a b).1) j
      (orb hT x (-(j : ℤ))) (orb hT x' (-(j : ℤ)))
    rw [iterate_orb_neg, iterate_orb_neg] at hlow
    have hdiv : ‖orb hT x (-(j : ℤ)) - orb hT x' (-(j : ℤ))‖ ≤ c₁⁻¹ ^ j * ‖x.1 - x'.1‖ := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hc₁ j), mul_comm]; exact hlow
    calc c₂ ^ j * ‖orb hT x (-(j : ℤ)) - orb hT x' (-(j : ℤ))‖
        ≤ (c₂ / c₁) ^ j * ‖x.1 - x'.1‖ := (mul_le_mul_of_nonneg_left hdiv
          (pow_nonneg hc₂pos.le j)).trans_eq (by
          rw [← mul_assoc, ← mul_pow, inv_eq_one_div, mul_one_div])
      _ ≤ (c₂ / c₁) ^ k * η := mul_le_mul
          (pow_le_pow_right₀ ((one_le_div hc₁).mpr hc₁₂) hj) hx' (norm_nonneg _)
          (pow_nonneg (div_nonneg hc₂pos.le hc₁.le) k)
      _ = ε / 2 := by dsimp only [η]; rw [mul_comm (ε / 2), ← mul_assoc, ← mul_pow,
          div_mul_div_cancel₀ hc₁.ne', div_self hc₂pos.ne', one_pow, one_mul]
  have hz0 := hrec k 0 (ε / 2) (half_pos hε).le (fun j hj ↦ by simpa using horb_le j hj) (by
    simpa using (mul_le_mul_of_nonneg_left ((norm_sub_le_max _ _).trans (max_le
      (norm_zAt_le hR hT hδ0 hdist x _) (norm_zAt_le hR hT hδ0 hdist x' _)))
      (pow_nonneg hc₂pos.le k)).trans hkδ)
  dsimp only [conjCore]
  rw [show (x.1 + zAt hR hT hδ0 hdist x 0) - (x'.1 + zAt hR hT hδ0 hdist x' 0) =
    (x.1 - x'.1) + (zAt hR hT hδ0 hdist x 0 - zAt hR hT hδ0 hdist x' 0) by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hx'.trans hη_lt.le) (hz0.trans (half_le_self hε.le)))

private lemma claim3_homeomorphism_2_on_wanderingSet {ρ : ℝ}
    (hR : IsBiLipschitzContraction c₁ c₂ R) (hT : IsBiLipschitzContraction c₁ c₂ T)
    (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ) (hρT : IsRhoOpen (Set.range T) ρ)
    (hiter : ∀ (n : ℕ) (u w : X), ‖T^[n] u - T^[n] w‖ = ‖R^[n] u - R^[n] w‖)
    (x : coreSet T) {η : ℝ} {N n : ℕ} (hη : η * (1 / c₁) ^ N ≤ ρ)
    {v : X} (hv : v ∈ complRange T) (hclose : ‖x.1 - T^[n] v‖ ≤ η) :
    ‖conjFun hR hT hδ0 hdist x.1 - conjFun hR hT hδ0 hdist (T^[n] v)‖ ≤ max (δ * c₂ ^ N) η := by
  obtain ⟨hc₁, hc₁₂, hc₂, hRlip⟩ := isBiLipschitzContraction_iff.mp hR
  obtain ⟨_, _, _, hTlip⟩ := isBiLipschitzContraction_iff.mp hT
  have hc₂0 : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le
  have hNn : N ≤ n := by
    by_contra hlt
    have hlow := pow_mul_le_norm_iterate hc₁.le (fun a b ↦ (hTlip a b).1) n (orb hT x (-(n : ℤ))) v
    rw [iterate_orb_neg] at hlow
    have hball_le : ‖orb hT x (-(n : ℤ)) - v‖ ≤ ρ := by
      calc ‖orb hT x (-(n : ℤ)) - v‖ ≤ η * (1 / c₁) ^ n := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hc₁ n), mul_comm]
            exact hlow.trans hclose
        _ ≤ η * (1 / c₁) ^ N := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ ((one_le_div hc₁).mpr (hc₁₂.trans_lt hc₂).le) (not_le.mp hlt).le)
            ((norm_nonneg _).trans hclose)
        _ ≤ ρ := hη
    have horb_range : orb hT x (-(n : ℤ)) ∈ Set.range T := by
      have hmem : orb hT x (-(n : ℤ)) ∈ coreSet T := (((coreHomeo hT).toEquiv ^ (-(n : ℤ))) x).2
      rw [coreSet_eq_iInter_range hT.injective, Set.mem_iInter] at hmem; simpa using hmem 1
    exact hv ((isRhoOpen_iff.mp hρT).2 _ horb_range
      (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm, norm_sub_rev] using hball_le)))
  let x_n : coreSet T := ((coreHomeo hT).toEquiv ^ (-(n : ℤ))) x
  have hconj_n : R^[n] (conjCore hR hT hδ0 hdist x_n) = conjCore hR hT hδ0 hdist x := by
    dsimp only [x_n]; clear hclose hNn
    induction n generalizing x with | zero => simp | succ n ih =>
      rw [Function.iterate_succ_apply, Nat.cast_succ, neg_add, ← sub_eq_add_neg,
        show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply,
        zpow_neg_one, Equiv.Perm.inv_def]
      let u := ((coreHomeo hT).toEquiv ^ (-(n : ℤ))) x
      change R^[n] (R (conjCore hR hT hδ0 hdist ((coreHomeo hT).symm u))) = _
      rw [conjCore_conj hR hT hδ0 hdist ((coreHomeo hT).symm u), (coreHomeo hT).apply_symm_apply u]
      exact ih x
  rw [conjFun_of_mem_coreSet hR hT hδ0 hdist x.2, conjFun_apply_iterate hR hT hδ0 hdist hv,
    ← hconj_n, show R^[n] (conjCore hR hT hδ0 hdist x_n) - R^[n] v =
      (R^[n] (conjCore hR hT hδ0 hdist x_n) - R^[n] x_n.1) + (R^[n] x_n.1 - R^[n] v) by abel]
  have hx_n_val : T^[n] x_n.1 = x.1 := iterate_orb_neg hT x n
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_
    (by rw [← hiter n x_n.1 v, hx_n_val]; exact hclose))
  have hdiff_x : ‖conjCore hR hT hδ0 hdist x_n - x_n.1‖ ≤ δ := by
    dsimp only [conjCore]; rw [add_sub_cancel_left]; exact norm_zAt_le hR hT hδ0 hdist x_n 0
  exact (norm_iterate_le_pow_mul hc₂0 (fun a b ↦ (hRlip a b).2) n _ _).trans
    (((mul_le_mul_of_nonneg_left hdiff_x (pow_nonneg hc₂0 n)).trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc₂0 hc₂.le hNn) hδ0))

end Claims

private lemma continuous_conjFun_padic {p : ℕ} [Fact p.Prime] {c₁ c₂ ρ δ : ℝ}
    {R T : ℚ_[p] → ℚ_[p]} (hR : IsBiLipschitzContraction c₁ c₂ R)
    (hT : IsBiLipschitzContraction c₁ c₂ T) (hδ0 : 0 ≤ δ) (hdist : ∀ y, ‖T y - R y‖ ≤ δ)
    (hopenT : IsOpen (Set.range T)) (hρT : IsRhoOpen (Set.range T) ρ)
    (hiter : ∀ (n : ℕ) (u w : ℚ_[p]), ‖T^[n] u - T^[n] w‖ = ‖R^[n] u - R^[n] w‖) :
    Continuous (conjFun hR hT hδ0 hdist) := by
  obtain ⟨hc₁, hc₁₂, hc₂, _⟩ := isBiLipschitzContraction_iff.mp hR
  have hc₂0 : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le; have hρpos : 0 < ρ := (isRhoOpen_iff.mp hρT).1
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ wanderingSet T
  · exact continuousAt_conjFun_of_mem_wanderingSet hR hT hδ0 hdist hopenT hx
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos (half_pos hε) (lt_max_of_lt_right zero_lt_one)) hc₂
    have hδcN : δ * c₂ ^ N ≤ ε / 2 := by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (le_max_left δ 1) (pow_nonneg hc₂0 N)).trans
        ((lt_div_iff₀ (lt_max_of_lt_right zero_lt_one)).mp hN).le
    obtain ⟨η₁, hη₁, _, hclaim1⟩ :=
      claim3_homeomorphism_2_on_coreSet hR hT hδ0 hdist ⟨x, hx⟩ (half_pos hε)
    let η₂ : ℝ := min (ρ * c₁ ^ N) (ε / 2)
    have hη₂_rho : η₂ * (1 / c₁) ^ N ≤ ρ := (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (pow_nonneg (one_div_nonneg.mpr hc₁.le) N)).trans_eq
      (by rw [mul_assoc, ← mul_pow, mul_one_div_cancel hc₁.ne', one_pow, mul_one])
    refine ⟨min η₁ η₂, lt_min hη₁ (lt_min (mul_pos hρpos (pow_pos hc₁ N)) (half_pos hε)),
      fun {x'} hx' ↦ ?_⟩; rw [dist_eq_norm]
    by_cases hx'w : x' ∈ wanderingSet T
    · obtain ⟨n, v, hv, rfl⟩ := mem_wanderingSet_iff.mp hx'w
      have hclose : ‖x - T^[n] v‖ ≤ η₂ := by
        rw [norm_sub_rev]; exact (by simpa [dist_eq_norm] using hx' : ‖T^[n] v - x‖ < _).le.trans
          (min_le_right _ _)
      rw [norm_sub_rev]
      exact (claim3_homeomorphism_2_on_wanderingSet hR hT hδ0 hdist hρT hiter ⟨x, hx⟩
        hη₂_rho hv hclose).trans_lt (max_lt (hδcN.trans_lt (half_lt_self hε))
        ((min_le_right _ _).trans_lt (half_lt_self hε)))
    · have hclose : ‖x - x'‖ ≤ η₁ := by
        rw [norm_sub_rev]; exact (by simpa [dist_eq_norm] using hx' : ‖x' - x‖ < _).le.trans
          (min_le_left _ _)
      rw [conjFun_of_mem_coreSet hR hT hδ0 hdist hx,
        conjFun_of_mem_coreSet hR hT hδ0 hdist hx'w, norm_sub_rev]
      exact (hclaim1 ⟨x', hx'w⟩ hclose).trans_lt (half_lt_self hε)

/-- Every scaling bi-Lipschitz contraction $R : \mathbb{Q}_p \to \mathbb{Q}_p$ with open image is
strongly Lipschitz structurally stable. -/
theorem theorem3_contractions_padic {p : ℕ} [Fact p.Prime] {c₁ c₂ : ℝ} {R : ℚ_[p] → ℚ_[p]}
    (hR : IsBiLipschitzContraction c₁ c₂ R) (hopen : IsOpen (Set.range R))
    (hscal : IsScaling p R) :
    IsStronglyLipschitzStructurallyStable R := by
  rw [isStronglyLipschitzStructurallyStable_iff]
  obtain ⟨ρ, hρpos, hρ⟩ :=
    exists_isRhoOpen_range_of_isBiLipschitzContraction_isScaling_padic hR hscal
  have hc₁ := (isBiLipschitzContraction_iff.mp hR).1
  intro ε hε; let δ : ℝ := min (min (ρ / 2) (c₁ / 2)) ε
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hρpos) (half_pos hc₁)) hε
  refine ⟨δ, hδ0, fun φ hφ ↦ ?_⟩; let T : ℚ_[p] → ℚ_[p] := R + φ
  have hδc : δ ≤ c₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hT := isBiLipschitzContraction_add_of_isDeltaLipschitz hR hδc hφ
  have hreg := range_add_eq_of_isRhoOpen hR hρ hδ0 hδc
    ((min_le_left _ _).trans (min_le_left _ _)) hφ
  have hiter : ∀ (n : ℕ) (u w : ℚ_[p]), ‖T^[n] u - T^[n] w‖ = ‖R^[n] u - R^[n] w‖ :=
    (isScaling_add_and_norm_iterate_eq_padic hc₁
      (fun u w ↦ ((isBiLipschitzContraction_iff.mp hR).2.2.2 u w).1) hscal hδc hφ).2
  have hdist : ∀ y, ‖T y - R y‖ ≤ δ := fun y ↦ by simpa [T] using (isDeltaLipschitz_iff.mp hφ).2 y
  have hdist' : ∀ y, ‖R y - T y‖ ≤ δ := fun y ↦ by rw [norm_sub_rev]; exact hdist y
  exact conjHomeo_spec hR hT hδ0.le (min_le_right _ _) hdist hdist' hreg
    (continuous_conjFun_padic hR hT hδ0.le hdist (hreg ▸ hopen) (hreg ▸ hρ) hiter)
    (continuous_conjFun_padic hT hR hδ0.le hdist' hopen hρ (fun n u w ↦ (hiter n u w).symm))

end TheoremPadic

end Dynamics.PadicNonInvertible
