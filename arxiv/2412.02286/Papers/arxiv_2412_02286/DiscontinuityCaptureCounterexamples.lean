module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02286.SmoothnessIndicators
public import Papers.arxiv_2412_02286.Weights

/-!
# Discontinuity-Capture and Smoothness-Indicator Counterexamples

Formalization under standard Lean axioms of standing-assumption counterexamples illustrating
the exact hypotheses required for the near-interface $O(h)$ accuracy estimate and the
smoothness-indicator jump lower bound:

1. **Diameter vs. radius at distance $h(1 + \varepsilon_0)$
   (`counterexample_teo3new_diameter_vs_radius`)**: replacing ball diameter
   $h(1 + \varepsilon_0)$ by radius $h(1 + \varepsilon_0)$ leaves
   $(D^+ \cap B(x_0, c h)) \cap \chi_N = \emptyset$ on shifted quasi-uniform 1D grids even
   though $D^+ \cap B(x_0, c h)$ contains an open ball of diameter $h(1 + \varepsilon_0)$; by
   stencil reflection symmetry, $I_{k_-} = I_{k_+}$ and the WENO-Shepard error remains $O(1)$
   simultaneously for every $\varepsilon > 0$ and $t \in \mathbb{R}$ as $h \to 0^+$.
2. **Fixed $\varepsilon > 0$ vs. $\varepsilon = O(h^2)$ scaling
   (`counterexample_teo3new_fixed_eps`)**: holding $\varepsilon > 0$ fixed (such as
   $\varepsilon = 10^{-14}$) rather than scaling $\varepsilon = O(h^2)$ prevents
   $(\varepsilon + I_i)^{-t}$ from blowing up on active smooth 3-node stencils with $I_i = 0$,
   leaving $O(1)$ error at distance $h(1 + \varepsilon_0)$ from $\Gamma$ as $h \to 0^+$.
3. **Low-cardinality stencil vanishing of $I_i$ (`counterexample_P2_low_card_stencil`)**: on
   quasi-uniform cell-centered $m \times m$ grids in $\Omega = (0, 2)^2 \subset \mathbb{R}^2$
   ($c = 2$, fill distance $h = \sqrt{2}/m \to 0^+$, separation radius $h / \sqrt{2}$), the
   corner stencil $\mathcal{S}_{i_0}$ has cardinality $2 + 1 = 3$ and crosses the line
   $\Gamma = \{2x - y = 0\}$, yet is interpolated exactly by a linear polynomial
   $p \in \Pi_1(\mathbb{R}^2)$, giving $I_{i_0} = 0$ despite crossing the jump.

## Main declarations

* `Papers.arxiv_2412_02286.counterexample_teo3new_diameter_vs_radius`
* `Papers.arxiv_2412_02286.counterexample_teo3new_fixed_eps`
* `Papers.arxiv_2412_02286.counterexample_P2_low_card_stencil`

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v1`):
* Section 2.1, Property P2:
  `counterexample_P2_low_card_stencil`.
* Section 3, Theorem 3.3: `counterexample_teo3new_diameter_vs_radius`,
  `counterexample_teo3new_fixed_eps`.

## Formalization Notes

Each theorem in this module provides a formal counterexample under the paper's standing assumptions
for an omitted or unstated hypothesis documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Function
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_02286

private lemma norm_fin_one (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma dist_fin_one (u v : EuclideanSpace ℝ (Fin 1)) : dist u v = |u 0 - v 0| := by
  rw [dist_eq_norm, norm_fin_one]
  rfl

private lemma sum_shiftedWeight_pos_nonneg_on {N n : ℕ} {ω : ℝ → ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r) :
    ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
  intro x hx
  have hne_N : Nonempty (Fin N) := by
    by_contra hempty
    have hh0 : h = 0 := by
      rw [hh, Set.range_eq_empty_iff.mpr ⟨fun j ↦ hempty ⟨j⟩⟩, Metric.fillDistance_empty_left]
    linarith
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist x (nodes j))
    Finset.univ_nonempty
  have hdist_le : dist x (nodes j₀) ≤ h :=
    ((Metric.le_infDist (Set.range_nonempty nodes)).mpr (by
      rintro _ ⟨j, rfl⟩; exact hj₀ j (Finset.mem_univ j))).trans
      ((Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mp hh.symm.le x hx)
  have hmem : ‖nodes j₀ - x‖ / h ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) hh_pos.le,
      (div_le_one hh_pos).mpr (by simpa only [dist_eq_norm, norm_sub_rev] using hdist_le)⟩
  exact lt_of_lt_of_le (by rw [shiftedWeight_def]; exact hω_pos _ hmem)
    (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ by
      rw [shiftedWeight_def]; exact hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le))
      (Finset.mem_univ j₀))

private lemma ind_le_one_of_zero_one {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j, 0 ≤ f (nodes j) ∧ f (nodes j) ≤ 1) (k : Fin N) :
    smoothnessIndicator nodes R f k ≤ 1 := by
  let S := stencil nodes R k
  have hS_ne : S.Nonempty := Finset.card_pos.mp (card_stencil_pos nodes hR k)
  rw [smoothnessIndicator_def]
  refine (smoothnessIndicatorOn_le_rms_sub hS_ne f
    (RadialBasis.const_mem_euclideanPolySubspace n 1 0)).trans ?_
  rw [Real.sqrt_le_one]
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_le : ∑ y ∈ S, (f y - 0) ^ 2 ≤ (S.card : ℝ) := by
    calc ∑ y ∈ S, (f y - 0) ^ 2
        ≤ ∑ _y ∈ S, (1 : ℝ) := Finset.sum_le_sum fun y hy ↦ by
          obtain ⟨j, -, rfl⟩ := (mem_stencil_iff nodes R k y).mp hy
          obtain ⟨h0, h1⟩ := hf j; rw [sub_zero]; nlinarith
      _ = S.card := by simp
  calc (S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - 0) ^ 2 ≤ (S.card : ℝ)⁻¹ * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

private noncomputable def grid1D (m : ℕ) (k : Fin (4 * m)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * (1 / (2 * (m : ℝ))))

private lemma grid1D_props {m : ℕ} (hm : 4 ≤ m) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-2 : ℝ) 2}
    let h : ℝ := 1 / (2 * (m : ℝ))
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      Function.Injective (grid1D m) ∧ (∀ k, grid1D m k ∈ Ω) ∧
      Metric.fillDistance (Set.range (grid1D m)) Ω = h ∧
      Metric.separationRadius (Set.range (grid1D m)) = h := by
  intro Ω h
  have hh_pos : 0 < h := by positivity
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_fin_one]; exact abs_lt.mpr hy
  have hΩ_conv : Convex ℝ Ω :=
    (convex_Ioo (-2 : ℝ) 2).linear_preimage
      ({ toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)
  have hcoord : ∀ k : Fin (4 * m),
      (grid1D m k) 0 = ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h := fun k ↦ by
    simp [grid1D, h]
  have hinj : Function.Injective (grid1D m) := fun j k hjk ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hjk
    rw [hcoord j, hcoord k] at h0
    have hz : (2 * (j : ℤ) - 4 * (m : ℤ) + 1 : ℤ) = 2 * (k : ℤ) - 4 * (m : ℤ) + 1 :=
      Int.cast_injective (mul_right_cancel₀ hh_pos.ne' h0)
    have hjk_val : (j : ℕ) = (k : ℕ) := by omega
    exact Fin.ext hjk_val
  have h4m : (4 * (m : ℝ)) * h = 2 := by simp only [h]; field_simp; norm_num
  have hmem : ∀ k : Fin (4 * m), grid1D m k ∈ Ω := fun k ↦ by
    have hk_lt : (k : ℤ) < 4 * (m : ℤ) := by exact_mod_cast k.isLt
    have hloZ : -4 * (m : ℤ) + 1 ≤ 2 * (k : ℤ) - 4 * (m : ℤ) + 1 := by omega
    have hhiZ : 2 * (k : ℤ) - 4 * (m : ℤ) + 1 ≤ 4 * (m : ℤ) - 1 := by omega
    have hloR : (-4 * (m : ℝ) + 1) ≤ ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) := by
      exact_mod_cast hloZ
    have hhiR : ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) ≤ 4 * (m : ℝ) - 1 := by
      exact_mod_cast hhiZ
    have hlo : (-4 * (m : ℝ) + 1) * h ≤ (grid1D m k) 0 := by
      rw [hcoord k]; exact mul_le_mul_of_nonneg_right hloR hh_pos.le
    have hhi : (grid1D m k) 0 ≤ (4 * (m : ℝ) - 1) * h := by
      rw [hcoord k]; exact mul_le_mul_of_nonneg_right hhiR hh_pos.le
    exact ⟨by linarith, by linarith⟩
  let k₀ : Fin (4 * m) := ⟨0, by omega⟩
  let k₁ : Fin (4 * m) := ⟨1, by omega⟩
  have hne01 : grid1D m k₀ ≠ grid1D m k₁ :=
    hinj.ne (Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega))
  have hdist01 : dist (grid1D m k₀) (grid1D m k₁) = 2 * h := by
    have hdiff : ((2 * (k₀ : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h -
        ((2 * (k₁ : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h = -(2 * h) := by
      dsimp [k₀, k₁]; push_cast; ring
    rw [dist_fin_one, hcoord k₀, hcoord k₁, hdiff, abs_neg, abs_of_pos (by positivity)]
  have hsep : Metric.separationRadius (Set.range (grid1D m)) = h := by
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.range (grid1D m)
    rw [Metric.separationRadius_def]
    have hle : 2 * h ≤ sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) := by
      refine le_csInf ⟨dist (grid1D m k₀) (grid1D m k₁),
        ⟨(⟨grid1D m k₀, ⟨k₀, rfl⟩⟩, ⟨grid1D m k₁, ⟨k₁, rfl⟩⟩),
          fun heq ↦ hne01 (Subtype.ext_iff.mp heq), rfl⟩⟩ ?_
      rintro _ ⟨⟨p₁, p₂⟩, hj, rfl⟩
      obtain ⟨j₁, hj₁⟩ := p₁.2
      obtain ⟨j₂, hj₂⟩ := p₂.2
      have hne12 : (j₁ : ℤ) ≠ (j₂ : ℤ) := fun heq ↦
        hj (Subtype.ext (hj₁.symm.trans ((congrArg (grid1D m) (Fin.ext (by omega))).trans hj₂)))
      have habs1Z : (1 : ℤ) ≤ |(j₁ : ℤ) - (j₂ : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr hne12)
      have habs1 : (1 : ℝ) ≤ |((j₁ : ℤ) - (j₂ : ℤ) : ℤ)| := by exact_mod_cast habs1Z
      change 2 * h ≤ dist p₁.1 p₂.1
      rw [← hj₁, ← hj₂, dist_fin_one, hcoord j₁, hcoord j₂,
        show ((2 * (j₁ : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h -
          ((2 * (j₂ : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h =
          (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (2 * h) by push_cast; ring,
        abs_mul, abs_of_pos (mul_pos zero_lt_two hh_pos)]
      calc 2 * h = (1 : ℝ) * (2 * h) := (one_mul _).symm
        _ ≤ (((|(j₁ : ℤ) - (j₂ : ℤ)| : ℤ) : ℝ)) * (2 * h) :=
            mul_le_mul_of_nonneg_right habs1 (mul_pos zero_lt_two hh_pos).le
        _ = |(((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ)| * (2 * h) := by push_cast; rfl
    have hge : sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) ≤ 2 * h :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
        ⟨(⟨grid1D m k₀, ⟨k₀, rfl⟩⟩, ⟨grid1D m k₁, ⟨k₁, rfl⟩⟩),
          fun heq ↦ hne01 (Subtype.ext_iff.mp heq), hdist01⟩
    linarith
  have hfill : Metric.fillDistance (Set.range (grid1D m)) Ω = h := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
    refine le_antisymm ((Metric.fillDistance_le_iff ⟨0, h0_mem⟩ hΩ_bdd).mpr fun y hy ↦ ?_) ?_
    · rcases le_or_gt (y 0) ((-4 * (m : ℝ) + 1) * h) with hL | hL
      · refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self k₀)).trans ?_
        rw [dist_fin_one, hcoord k₀, show (k₀ : ℤ) = 0 by rfl]; push_cast
        rw [abs_of_nonpos (by linarith)]; linarith [hy.1]
      · rcases le_or_gt ((4 * (m : ℝ) - 1) * h) (y 0) with hR | hR
        · let kLast : Fin (4 * m) := ⟨4 * m - 1, by omega⟩
          refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self kLast)).trans ?_
          rw [dist_fin_one, hcoord kLast]
          have hkL : (kLast : ℤ) = 4 * (m : ℤ) - 1 := by
            dsimp [kLast]; rw [Int.ofNat_sub (by omega)]; push_cast; ring
          rw [hkL]; push_cast; rw [abs_of_nonneg (by linarith)]; linarith [hy.2]
        · let t : ℝ := (y 0 / h + 4 * (m : ℝ) - 1) / 2
          let q : ℤ := ⌊t + 1 / 2⌋
          have ht_gt : 0 < t := by
            have hlt := (lt_div_iff₀ hh_pos).mpr hL
            dsimp [t]; linarith
          have ht_lt : t < 4 * (m : ℝ) - 1 := by
            have hlt := (div_lt_iff₀ hh_pos).mpr hR
            dsimp [t]; linarith
          have hq_ge : 0 ≤ q := Int.floor_nonneg.mpr (by linarith)
          have hq_ltR : (q : ℝ) < 4 * (m : ℝ) := by
            have := Int.floor_le (t + 1 / 2); linarith
          have hq_lt : q < 4 * (m : ℤ) := by exact_mod_cast hq_ltR
          let kq : Fin (4 * m) := ⟨q.toNat, by omega⟩
          refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self kq)).trans ?_
          rw [dist_fin_one, hcoord kq, Int.toNat_of_nonneg hq_ge,
            show y 0 - ((2 * q - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h = 2 * h * (t - q) by
              push_cast; simp only [t]; field_simp; ring, abs_mul, abs_of_pos (by positivity)]
          have hfl1 : (q : ℝ) ≤ t + 1 / 2 := Int.floor_le _
          have hfl2 : t + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
          have habs : |t - q| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith
    · have hinf : h ≤ Metric.infDist (0 : EuclideanSpace ℝ (Fin 1)) (Set.range (grid1D m)) := by
        refine (Metric.le_infDist ⟨grid1D m k₀, Set.mem_range_self k₀⟩).mpr ?_
        rintro _ ⟨k, rfl⟩
        rw [dist_fin_one, hcoord k, show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 by rfl, zero_sub,
          abs_neg, abs_mul, abs_of_pos hh_pos]
        have hne0 : (2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) ≠ 0 := by omega
        have habs1Z : (1 : ℤ) ≤ |2 * (k : ℤ) - 4 * (m : ℤ) + 1| := Int.one_le_abs hne0
        have habs1 : (1 : ℝ) ≤ |(2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ)| := by exact_mod_cast habs1Z
        calc h = (1 : ℝ) * h := (one_mul h).symm
          _ ≤ (((|2 * (k : ℤ) - 4 * (m : ℤ) + 1| : ℤ) : ℝ)) * h :=
              mul_le_mul_of_nonneg_right habs1 hh_pos.le
          _ = |((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ)| * h := by push_cast; rfl
      exact hinf.trans (Metric.le_fillDistance_of_mem hΩ_bdd h0_mem)
  exact ⟨hΩ_open, hΩ_bdd, hΩ_conv, hinj, hmem, hfill, hsep⟩

private lemma grid1D_weno_err_ge {m : ℕ} (_hm : 4 ≤ m) {c : ℝ} (_hc : 0 < c) {ω : ℝ → ℝ}
    (hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r) (hω_le1 : ∀ r ≥ 0, ω r ≤ 1)
    (hω_supp : ∀ r ≥ c, ω r = 0) {eps : ℝ} (heps : 0 < eps)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (hx₀_nonneg : 0 ≤ x₀ 0)
    (kNeg : Fin (4 * m)) (hkNeg_neg : (grid1D m kNeg) 0 < 0)
    (S_act : Finset (Fin (4 * m)))
    (hS_act : ∀ k : Fin (4 * m), ‖grid1D m k - x₀‖ < c * (1 / (2 * (m : ℝ))) → k ∈ S_act)
    {w₀ : ℝ} (hw₀_pos : 0 < w₀)
    (hw₀_le : w₀ ≤ shiftedWeight ω (1 / (2 * (m : ℝ))) (grid1D m kNeg) x₀) :
    let h := 1 / (2 * (m : ℝ))
    let nodes := grid1D m
    let fTil : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ if 0 ≤ y 0 then 1 else 0
    let ind := smoothnessIndicator nodes (c * h) fTil
    let E₀ := w₀ * eps ^ (4 : ℝ) / ((S_act.card : ℝ) * (eps + 1) ^ (4 : ℝ))
    0 < E₀ ∧ E₀ ≤ |fTil x₀ - wenoShepardInterp ω h nodes ind eps 4 fTil x₀| := by
  intro h nodes fTil ind E₀
  have hh_pos : 0 < h := by positivity
  have hS_pos : (0 : ℝ) < S_act.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨kNeg, hS_act kNeg (by
      by_contra hge
      have hw0 : shiftedWeight ω h (nodes kNeg) x₀ = 0 := by
        rw [shiftedWeight_def]; exact hω_supp _ ((le_div_iff₀ hh_pos).mpr (not_lt.mp hge))
      linarith)⟩)
  have hE₀_pos : 0 < E₀ := by positivity
  refine ⟨hE₀_pos, ?_⟩
  have hrange : ∀ k : Fin (4 * m), 0 ≤ fTil (nodes k) ∧ fTil (nodes k) ≤ 1 := fun k ↦ by
    dsimp only [fTil]; split_ifs <;> norm_num
  have hind_le1 : ∀ k : Fin (4 * m), ind k ≤ 1 :=
    ind_le_one_of_zero_one nodes (by positivity) hrange
  have hind_pos : ∀ k : Fin (4 * m), 0 < eps + ind k := fun k ↦
    lt_of_lt_of_le heps (le_add_of_nonneg_right (smoothnessIndicator_nonneg nodes (c * h) fTil k))
  have hw_nonneg : ∀ k : Fin (4 * m), 0 ≤ shiftedWeight ω h (nodes k) x₀ := fun k ↦
    hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le)
  have hsum_pos : 0 < ∑ j : Fin (4 * m), shiftedWeight ω h (nodes j) x₀ :=
    lt_of_lt_of_le (lt_of_lt_of_le hw₀_pos hw₀_le)
      (Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ kNeg))
  let F : Finset (Fin (4 * m)) := Finset.univ.filter fun k ↦ ‖nodes k - x₀‖ < c * h
  have hden_le : ∑ k : Fin (4 * m), shiftedWeight ω h (nodes k) x₀ / (eps + ind k) ^ (4 : ℝ) ≤
      (S_act.card : ℝ) / eps ^ (4 : ℝ) := by
    have hsum_eq : ∑ k : Fin (4 * m), shiftedWeight ω h (nodes k) x₀ / (eps + ind k) ^ (4 : ℝ) =
        ∑ k ∈ F, shiftedWeight ω h (nodes k) x₀ / (eps + ind k) ^ (4 : ℝ) := by
      symm
      exact Finset.sum_filter_of_ne fun k _ hne ↦ by_contra fun hnot ↦ by
        have hw0 : shiftedWeight ω h (nodes k) x₀ = 0 := by
          rw [shiftedWeight_def]; exact hω_supp _ ((le_div_iff₀ hh_pos).mpr (not_lt.mp hnot))
        exact hne (by rw [hw0, zero_div])
    have hterm_le : ∀ k ∈ F,
        shiftedWeight ω h (nodes k) x₀ / (eps + ind k) ^ (4 : ℝ) ≤ 1 / eps ^ (4 : ℝ) := fun k _ ↦ by
      have hw1 : shiftedWeight ω h (nodes k) x₀ ≤ 1 := by
        rw [shiftedWeight_def]; exact hω_le1 _ (div_nonneg (norm_nonneg _) hh_pos.le)
      exact div_le_div₀ (by positivity : (0 : ℝ) ≤ 1) hw1 (Real.rpow_pos_of_pos heps 4)
        (Real.rpow_le_rpow heps.le
          (by linarith [smoothnessIndicator_nonneg nodes (c * h) fTil k]) (by norm_num))
    have hF_le : (F.card : ℝ) ≤ S_act.card :=
      Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ hS_act k (Finset.mem_filter.mp hk).2)
    rw [hsum_eq]
    calc ∑ k ∈ F, shiftedWeight ω h (nodes k) x₀ / (eps + ind k) ^ (4 : ℝ)
        ≤ ∑ _k ∈ F, 1 / eps ^ (4 : ℝ) := Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ) * (1 / eps ^ (4 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S_act.card : ℝ) * (1 / eps ^ (4 : ℝ)) := mul_le_mul_of_nonneg_right hF_le (by positivity)
      _ = (S_act.card : ℝ) / eps ^ (4 : ℝ) := by ring
  have hw_kNeg_ge : E₀ ≤ wenoWeight ω h nodes ind eps 4 kNeg x₀ := by
    rw [wenoWeight_eq_shiftedWeight_div ω h nodes ind eps 4 kNeg x₀ hsum_pos hind_pos]
    have hnum_ge : w₀ / (eps + 1) ^ (4 : ℝ) ≤
        shiftedWeight ω h (nodes kNeg) x₀ / (eps + ind kNeg) ^ (4 : ℝ) :=
      div_le_div₀ (hw_nonneg kNeg) hw₀_le (Real.rpow_pos_of_pos (hind_pos kNeg) 4)
        (Real.rpow_le_rpow (hind_pos kNeg).le (by linarith [hind_le1 kNeg]) (by norm_num))
    have hden_pos : 0 < ∑ k : Fin (4 * m),
        shiftedWeight ω h (nodes k) x₀ / (eps + ind k) ^ (4 : ℝ) :=
      lt_of_lt_of_le (div_pos (lt_of_lt_of_le hw₀_pos hw₀_le)
          (Real.rpow_pos_of_pos (hind_pos kNeg) 4))
        (Finset.single_le_sum (fun k _ ↦ div_nonneg (hw_nonneg k)
          (Real.rpow_nonneg (hind_pos k).le 4)) (Finset.mem_univ kNeg))
    calc E₀ = (w₀ / (eps + 1) ^ (4 : ℝ)) / ((S_act.card : ℝ) / eps ^ (4 : ℝ)) := by
            simp only [E₀, div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
      _ ≤ (shiftedWeight ω h (nodes kNeg) x₀ / (eps + ind kNeg) ^ (4 : ℝ)) /
            ∑ k : Fin (4 * m), shiftedWeight ω h (nodes k) x₀ / (eps + ind k) ^ (4 : ℝ) :=
          div_le_div₀ (div_nonneg (hw_nonneg kNeg) (Real.rpow_nonneg (hind_pos kNeg).le 4))
            hnum_ge hden_pos hden_le
  let W : Fin (4 * m) → ℝ := fun k ↦ wenoWeight ω h nodes ind eps 4 k x₀
  have hW_nonneg : ∀ k, 0 ≤ W k := fun k ↦ by
    rw [show W k = _ from
      wenoWeight_eq_shiftedWeight_div ω h nodes ind eps 4 k x₀ hsum_pos hind_pos]
    exact div_nonneg (div_nonneg (hw_nonneg k) (Real.rpow_nonneg (hind_pos k).le 4))
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (hw_nonneg j) (Real.rpow_nonneg (hind_pos j).le 4))
  have hW_sum : ∑ k : Fin (4 * m), W k = 1 := by
    simp_rw [W, wenoWeight_eq_shiftedWeight_div ω h nodes ind eps 4 _ x₀ hsum_pos hind_pos,
      ← Finset.sum_div]
    exact div_self (ne_of_gt (lt_of_lt_of_le (div_pos (lt_of_lt_of_le hw₀_pos hw₀_le)
      (Real.rpow_pos_of_pos (hind_pos kNeg) 4)) (Finset.single_le_sum (fun k _ ↦
        div_nonneg (hw_nonneg k) (Real.rpow_nonneg (hind_pos k).le 4)) (Finset.mem_univ kNeg))))
  have hfkNeg : fTil (nodes kNeg) = 0 := by
    have hnot : ¬ (0 ≤ (nodes kNeg) 0) := not_le.mpr hkNeg_neg
    dsimp only [fTil]; split_ifs with hge
    · exact absurd hge hnot
    · rfl
  have hinterp_le : wenoShepardInterp ω h nodes ind eps 4 fTil x₀ ≤ 1 - E₀ := by
    rw [wenoShepardInterp_def]
    calc ∑ k : Fin (4 * m), W k * fTil (nodes k)
        ≤ ∑ k : Fin (4 * m), (if k = kNeg then 0 else W k) := Finset.sum_le_sum fun k _ ↦ by
          by_cases hk : k = kNeg
          · subst hk; rw [hfkNeg, mul_zero]; simp only [↓reduceIte, le_rfl]
          · simp only [hk, ↓reduceIte]; exact mul_le_of_le_one_right (hW_nonneg k) (hrange k).2
      _ = ∑ k : Fin (4 * m), (W k - if k = kNeg then W k else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      _ = (∑ k : Fin (4 * m), W k) - W kNeg := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ kNeg W]; simp
      _ = 1 - W kNeg := by rw [hW_sum]
      _ ≤ 1 - E₀ := sub_le_sub_left hw_kNeg_ge 1
  have hfx₀ : fTil x₀ = 1 := by
    dsimp only [fTil]; split_ifs with hge
    · rfl
    · exact absurd hx₀_nonneg hge
  rw [hfx₀, abs_of_nonneg (by linarith)]; linarith

private noncomputable def shiftedGrid1D (m : ℕ) (j : Fin (2 * m + 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (-2 + (1 / 5 + 2 * (j : ℝ)) * (4 / (4 * (m : ℝ) + 1)))

private lemma shiftedGrid1D_coord (m : ℕ) (j : Fin (2 * m + 1)) :
    (shiftedGrid1D m j) 0 =
      ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) * ((4 / (4 * (m : ℝ) + 1)) / 10) := by
  have hm_ne : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
  simp only [shiftedGrid1D, PiLp.single_apply, ↓reduceIte]
  push_cast
  field_simp
  ring

private lemma shiftedGrid1D_props {m : ℕ} (hm : 4 ≤ m) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-2 : ℝ) 2}
    let h : ℝ := 4 / (4 * (m : ℝ) + 1)
    Function.Injective (shiftedGrid1D m) ∧ (∀ j, shiftedGrid1D m j ∈ Ω) ∧
      (∀ j, (shiftedGrid1D m j) 0 ≠ 0) ∧
      Metric.fillDistance (Set.range (shiftedGrid1D m)) Ω = h ∧
      Metric.separationRadius (Set.range (shiftedGrid1D m)) = h := by
  intro Ω h
  have hh_pos : 0 < h := by positivity
  have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hh_le : h ≤ 4 / 17 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4m1 : (4 * (m : ℝ) + 1) * h = 4 := by simp only [h]; field_simp
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 2)).subset fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_fin_one]; exact abs_lt.mpr hy
  have hinj : Function.Injective (shiftedGrid1D m) := fun j₁ j₂ hj ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hj
    rw [shiftedGrid1D_coord, shiftedGrid1D_coord] at h0
    have hz : (20 * (j₁ : ℤ) - 20 * (m : ℤ) - 3 : ℤ) = 20 * (j₂ : ℤ) - 20 * (m : ℤ) - 3 :=
      Int.cast_injective (mul_right_cancel₀ (by positivity : (h / 10) ≠ 0) h0)
    exact Fin.ext (by omega)
  have hmem : ∀ j, shiftedGrid1D m j ∈ Ω := fun j ↦ by
    have hj_lt : (j : ℤ) ≤ 2 * (m : ℤ) := by
      have := j.isLt; omega
    have hloR : (-20 * (m : ℝ) - 5) < ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (-20 * (m : ℤ) - 5 : ℤ) < 20 * (j : ℤ) - 20 * (m : ℤ) - 3)
    have hhiR : ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) < 20 * (m : ℝ) + 5 := by
      exact_mod_cast (by omega : (20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) < 20 * (m : ℤ) + 5)
    have h2eq : (20 * (m : ℝ) + 5) * (h / 10) = 2 := by linarith
    have hm2eq : (-20 * (m : ℝ) - 5) * (h / 10) = -2 := by linarith
    rw [Set.mem_ofPred_eq, Set.mem_Ioo, shiftedGrid1D_coord]
    exact ⟨by nlinarith [mul_lt_mul_of_pos_right hloR (by positivity : 0 < h / 10)],
      by nlinarith [mul_lt_mul_of_pos_right hhiR (by positivity : 0 < h / 10)]⟩
  have hne0 : ∀ j, (shiftedGrid1D m j) 0 ≠ 0 := fun j ↦ by
    rw [shiftedGrid1D_coord]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (by positivity)
  have hdiff : ∀ j₁ j₂ : Fin (2 * m + 1),
      (shiftedGrid1D m j₁) 0 - (shiftedGrid1D m j₂) 0 =
        (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (2 * h) := fun j₁ j₂ ↦ by
    rw [shiftedGrid1D_coord, shiftedGrid1D_coord]; push_cast; ring
  let k₀ : Fin (2 * m + 1) := ⟨0, by omega⟩
  let k₁ : Fin (2 * m + 1) := ⟨1, by omega⟩
  have hne01 : shiftedGrid1D m k₀ ≠ shiftedGrid1D m k₁ :=
    hinj.ne (Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega))
  have hdist01 : dist (shiftedGrid1D m k₀) (shiftedGrid1D m k₁) = 2 * h := by
    rw [dist_fin_one, hdiff k₀ k₁]
    simp only [k₀, k₁, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
      Int.cast_neg, Int.cast_one, neg_one_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * h)]
  have hsep : Metric.separationRadius (Set.range (shiftedGrid1D m)) = h := by
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.range (shiftedGrid1D m)
    rw [Metric.separationRadius_def]
    have hle : 2 * h ≤ sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) := by
      refine le_csInf ⟨dist (shiftedGrid1D m k₀) (shiftedGrid1D m k₁),
        ⟨(⟨shiftedGrid1D m k₀, ⟨k₀, rfl⟩⟩, ⟨shiftedGrid1D m k₁, ⟨k₁, rfl⟩⟩),
          fun heq ↦ hne01 (Subtype.ext_iff.mp heq), rfl⟩⟩ ?_
      rintro _ ⟨⟨p₁, p₂⟩, hj, rfl⟩
      obtain ⟨j₁, hj₁⟩ := p₁.2
      obtain ⟨j₂, hj₂⟩ := p₂.2
      have hne12 : (j₁ : ℤ) ≠ (j₂ : ℤ) := fun heq ↦ hj (Subtype.ext
        (hj₁.symm.trans ((congrArg (shiftedGrid1D m) (Fin.ext (by omega))).trans hj₂)))
      have habs1 : (1 : ℝ) ≤ |(((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne12)
      change 2 * h ≤ dist p₁.1 p₂.1
      rw [← hj₁, ← hj₂, dist_fin_one, hdiff j₁ j₂, abs_mul,
        abs_of_pos (mul_pos zero_lt_two hh_pos)]
      nlinarith
    have hge : sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) ≤ 2 * h :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
        ⟨(⟨shiftedGrid1D m k₀, ⟨k₀, rfl⟩⟩, ⟨shiftedGrid1D m k₁, ⟨k₁, rfl⟩⟩),
          fun heq ↦ hne01 (Subtype.ext_iff.mp heq), hdist01⟩
    linarith
  have hfill : Metric.fillDistance (Set.range (shiftedGrid1D m)) Ω = h := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
    refine le_antisymm ((Metric.fillDistance_le_iff ⟨0, h0_mem⟩ hΩ_bdd).mpr fun y hy ↦ ?_) ?_
    · have hk₀_val : (shiftedGrid1D m k₀) 0 = -2 + (1 / 5 : ℝ) * h := by
        simp [shiftedGrid1D, k₀, h]
      let kLast : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
      have hkLast_val : (shiftedGrid1D m kLast) 0 = 2 - (4 / 5 : ℝ) * h := by
        simp only [shiftedGrid1D, kLast, h, PiLp.single_apply, ↓reduceIte]
        push_cast; linarith [h4m1]
      rcases le_or_gt (y 0) (-2 + (1 / 5 : ℝ) * h) with hL | hL
      · refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self k₀)).trans ?_
        rw [dist_fin_one, hk₀_val, abs_of_nonpos (by linarith)]; linarith [hy.1]
      · rcases le_or_gt (2 - (4 / 5 : ℝ) * h) (y 0) with hR | hR
        · refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self kLast)).trans ?_
          rw [dist_fin_one, hkLast_val, abs_of_nonneg (by linarith)]; linarith [hy.2]
        · let t : ℝ := (y 0 - (-2 + (1 / 5 : ℝ) * h)) / (2 * h)
          let q : ℤ := ⌊t + 1 / 2⌋
          have ht_gt : 0 < t := div_pos (by linarith) (by positivity)
          have ht_lt : t < 2 * (m : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            linarith [h4m1]
          have hq_ge : 0 ≤ q := Int.floor_nonneg.mpr (by linarith)
          have hq_ltR : (q : ℝ) < 2 * (m : ℝ) + 1 := by
            have := Int.floor_le (t + 1 / 2); linarith
          have hq_lt : q < 2 * (m : ℤ) + 1 := by exact_mod_cast hq_ltR
          let kq : Fin (2 * m + 1) := ⟨q.toNat, by omega⟩
          refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self kq)).trans ?_
          have hkq_val : (shiftedGrid1D m kq) 0 = -2 + (1 / 5 + 2 * (q : ℝ)) * h := by
            have hq_nat : ((kq : ℕ) : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq_ge
            simp only [shiftedGrid1D, h, PiLp.single_apply, ↓reduceIte, hq_nat]
          rw [dist_fin_one, hkq_val,
            show y 0 - (-2 + (1 / 5 + 2 * (q : ℝ)) * h) = 2 * h * (t - q) by
              simp only [t]; field_simp; ring,
            abs_mul, abs_of_pos (by positivity)]
          have hfl1 : (q : ℝ) ≤ t + 1 / 2 := Int.floor_le _
          have hfl2 : t + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
          have habs : |t - q| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith
    · let zMid01 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-2 + (6 / 5 : ℝ) * h)
      have hzMid01_mem : zMid01 ∈ Ω := by
        simp only [Ω, zMid01, Set.mem_ofPred_eq, Set.mem_Ioo, PiLp.single_apply, ↓reduceIte]
        constructor <;> linarith
      have hinf : h ≤ Metric.infDist zMid01 (Set.range (shiftedGrid1D m)) := by
        refine (Metric.le_infDist ⟨shiftedGrid1D m k₀, Set.mem_range_self k₀⟩).mpr ?_
        rintro _ ⟨j, rfl⟩
        rw [dist_fin_one, show zMid01 0 - (shiftedGrid1D m j) 0 =
            -((2 * (j : ℤ) - 1 : ℤ) : ℝ) * h by
          simp only [zMid01, shiftedGrid1D, h, PiLp.single_apply, ↓reduceIte]
          push_cast; ring]
        rw [abs_mul, abs_neg, abs_of_pos hh_pos]
        have habs1 : (1 : ℝ) ≤ |((2 * (j : ℤ) - 1 : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by omega : 2 * (j : ℤ) - 1 ≠ 0)
        nlinarith
      exact hinf.trans (Metric.le_fillDistance_of_mem hΩ_bdd hzMid01_mem)
  exact ⟨hinj, hmem, hne0, hfill, hsep⟩

private lemma shiftedGrid1D_stencil_symm {m : ℕ} (hm : 4 ≤ m) :
    let h : ℝ := 4 / (4 * (m : ℝ) + 1)
    let c : ℝ := 5 / 2
    let nodes := shiftedGrid1D m
    let fTil : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if 0 ≤ x 0 then 1 else 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((11 / 10 : ℝ) * h)
    let kNeg : Fin (2 * m + 1) := ⟨m, by omega⟩
    let kPos : Fin (2 * m + 1) := ⟨m + 1, by omega⟩
    (nodes kNeg) 0 = -(3 / 10 : ℝ) * h ∧
      (nodes kPos) 0 = (17 / 10 : ℝ) * h ∧
      (∀ j, j ≠ kNeg → j ≠ kPos → c * h ≤ ‖nodes j - x₀‖) ∧
      smoothnessIndicator nodes (c * h) fTil kNeg =
        smoothnessIndicator nodes (c * h) fTil kPos := by
  intro h c nodes fTil x₀ kNeg kPos
  have hh_pos : 0 < h := by positivity
  let kPrev : Fin (2 * m + 1) := ⟨m - 1, by omega⟩
  let kNext : Fin (2 * m + 1) := ⟨m + 2, by omega⟩
  have hkPrev_val : (nodes kPrev) 0 = -(23 / 10 : ℝ) * h := by
    rw [show nodes kPrev = shiftedGrid1D m kPrev from rfl, shiftedGrid1D_coord]
    simp only [kPrev]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hkNeg_val : (nodes kNeg) 0 = -(3 / 10 : ℝ) * h := by
    rw [show nodes kNeg = shiftedGrid1D m kNeg from rfl, shiftedGrid1D_coord]
    simp only [kNeg]; push_cast; ring
  have hkPos_val : (nodes kPos) 0 = (17 / 10 : ℝ) * h := by
    rw [show nodes kPos = shiftedGrid1D m kPos from rfl, shiftedGrid1D_coord]
    simp only [kPos]; push_cast; ring
  have hkNext_val : (nodes kNext) 0 = (37 / 10 : ℝ) * h := by
    rw [show nodes kNext = shiftedGrid1D m kNext from rfl, shiftedGrid1D_coord]
    simp only [kNext]; push_cast; ring
  have hout : ∀ j, j ≠ kNeg → j ≠ kPos → c * h ≤ ‖nodes j - x₀‖ := by
    intro j hj1 hj2
    have hj_cases : (j : ℤ) ≤ (m : ℤ) - 1 ∨ (m : ℤ) + 2 ≤ (j : ℤ) := by
      have h1 : (j : ℕ) ≠ m := fun heq ↦ hj1 (Fin.ext heq)
      have h2 : (j : ℕ) ≠ m + 1 := fun heq ↦ hj2 (Fin.ext heq)
      omega
    rw [norm_fin_one, PiLp.sub_apply, show x₀ 0 = (11 / 10 : ℝ) * h by simp [x₀],
      show nodes j = shiftedGrid1D m j from rfl, shiftedGrid1D_coord]
    rcases hj_cases with hle | hge
    · have hnum : ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) ≤ -23 := by
        exact_mod_cast (by omega : 20 * (j : ℤ) - 20 * (m : ℤ) - 3 ≤ -23)
      have hsub : ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) * (h / 10) -
          (11 / 10 : ℝ) * h ≤ -(5 / 2 : ℝ) * h := by nlinarith
      rw [abs_of_nonpos (by linarith)]; dsimp only [c]; linarith
    · have hnum : (37 : ℝ) ≤ ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (37 : ℤ) ≤ 20 * (j : ℤ) - 20 * (m : ℤ) - 3)
      have hsub : (5 / 2 : ℝ) * h ≤ ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) * (h / 10) -
          (11 / 10 : ℝ) * h := by nlinarith
      rw [abs_of_nonneg (by linarith)]; dsimp only [c]; linarith
  have hball_iff : ∀ j k : Fin (2 * m + 1),
      ‖nodes j - nodes k‖ < c * h ↔ |(j : ℤ) - (k : ℤ)| ≤ 1 := fun j k ↦ by
    rw [norm_fin_one, PiLp.sub_apply, show nodes j = shiftedGrid1D m j from rfl,
      show nodes k = shiftedGrid1D m k from rfl, shiftedGrid1D_coord, shiftedGrid1D_coord,
      show ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) * (h / 10) -
        ((20 * (k : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) * (h / 10) =
        (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (2 * h) by push_cast; ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
    constructor
    · intro hlt
      have hlt' : |(((j : ℤ) - (k : ℤ) : ℤ) : ℝ)| * 2 < 5 / 2 := by
        dsimp only [c] at hlt; rw [← mul_assoc] at hlt; exact lt_of_mul_lt_mul_right hlt hh_pos.le
      have hZ : |((j : ℤ) - (k : ℤ))| * 2 < 3 := by
        have : (|(((j : ℤ) - (k : ℤ) : ℤ) : ℝ)| : ℝ) * 2 < (3 : ℝ) := by linarith
        exact_mod_cast this
      omega
    · intro hle
      have hleR : |(((j : ℤ) - (k : ℤ) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hle
      dsimp only [c]; nlinarith
  have hkPrevZ : (kPrev : ℤ) = (m : ℤ) - 1 := by change ((m - 1 : ℕ) : ℤ) = _; omega
  have hkNegZ : (kNeg : ℤ) = m := rfl
  have hkPosZ : (kPos : ℤ) = (m : ℤ) + 1 := by change ((m + 1 : ℕ) : ℤ) = _; omega
  have hkNextZ : (kNext : ℤ) = (m : ℤ) + 2 := by change ((m + 2 : ℕ) : ℤ) = _; omega
  have hS_neg : stencil nodes (c * h) kNeg = ({kPrev, kNeg, kPos} : Finset _).image nodes := by
    ext y; rw [mem_stencil_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hball_iff j kNeg, abs_le, hkNegZ] at hj
      have hjZ : (j : ℤ) = (m : ℤ) - 1 ∨ (j : ℤ) = m ∨ (j : ℤ) = (m : ℤ) + 1 := by omega
      rcases hjZ with h1 | h1 | h1
      · exact ⟨kPrev, by simp, congrArg nodes (Fin.ext (by change m - 1 = (j : ℕ); omega))⟩
      · exact ⟨kNeg, by simp, congrArg nodes (Fin.ext (by change m = (j : ℕ); omega))⟩
      · exact ⟨kPos, by simp, congrArg nodes (Fin.ext (by change m + 1 = (j : ℕ); omega))⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, (hball_iff j kNeg).mpr (abs_le.mpr ?_), rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp only [hkPrevZ, hkNegZ, hkPosZ] <;> omega
  have hS_pos : stencil nodes (c * h) kPos = ({kNeg, kPos, kNext} : Finset _).image nodes := by
    ext y; rw [mem_stencil_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hball_iff j kPos, abs_le, hkPosZ] at hj
      have hjZ : (j : ℤ) = m ∨ (j : ℤ) = (m : ℤ) + 1 ∨ (j : ℤ) = (m : ℤ) + 2 := by omega
      rcases hjZ with h1 | h1 | h1
      · exact ⟨kNeg, by simp, congrArg nodes (Fin.ext (by change m = (j : ℕ); omega))⟩
      · exact ⟨kPos, by simp, congrArg nodes (Fin.ext (by change m + 1 = (j : ℕ); omega))⟩
      · exact ⟨kNext, by simp, congrArg nodes (Fin.ext (by change m + 2 = (j : ℕ); omega))⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, (hball_iff j kPos).mpr (abs_le.mpr ?_), rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp only [hkNegZ, hkPosZ, hkNextZ] <;> omega
  let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ EuclideanSpace.single 0 ((7 / 5 : ℝ) * h) - y
  have hT_invol : ∀ y, T (T y) = y := fun y ↦ by dsimp [T]; abel
  have hT_inj : Function.Injective T := fun a b hab ↦ by
    simpa [hT_invol] using congrArg T hab
  have hT_prev : T (nodes kPrev) = nodes kNext := by
    ext i; fin_cases i
    simp [T, hkPrev_val, hkNext_val]; ring
  have hT_neg : T (nodes kNeg) = nodes kPos := by
    ext i; fin_cases i
    simp [T, hkNeg_val, hkPos_val]; ring
  have hT_pos : T (nodes kPos) = nodes kNeg := by
    ext i; fin_cases i
    simp [T, hkPos_val, hkNeg_val]; ring
  have hS_img : stencil nodes (c * h) kPos = (stencil nodes (c * h) kNeg).image T := by
    rw [hS_pos, hS_neg, Finset.image_image]
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl | rfl | rfl, rfl⟩
      · exact ⟨kPos, Or.inr (Or.inr rfl), hT_pos⟩
      · exact ⟨kNeg, Or.inr (Or.inl rfl), hT_neg⟩
      · exact ⟨kPrev, Or.inl rfl, hT_prev⟩
    · rintro ⟨j, rfl | rfl | rfl, rfl⟩
      · exact ⟨kNext, Or.inr (Or.inr rfl), hT_prev.symm⟩
      · exact ⟨kPos, Or.inr (Or.inl rfl), hT_neg.symm⟩
      · exact ⟨kNeg, Or.inl rfl, hT_pos.symm⟩
  have hfTil_symm : ∀ y ∈ stencil nodes (c * h) kNeg, fTil (T y) = 1 - fTil y := by
    intro y hy
    rw [hS_neg, Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hT_prev]
      have h0 : (nodes kPrev) 0 < 0 := by rw [hkPrev_val]; linarith
      have h1 : 0 ≤ (nodes kNext) 0 := by rw [hkNext_val]; linarith
      simp [fTil, not_le.mpr h0, h1]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hT_neg]
        have h0 : (nodes kNeg) 0 < 0 := by rw [hkNeg_val]; linarith
        have h1 : 0 ≤ (nodes kPos) 0 := by rw [hkPos_val]; linarith
        simp [fTil, not_le.mpr h0, h1]
      · rw [Finset.mem_singleton.mp hj, hT_pos]
        have h0 : 0 ≤ (nodes kPos) 0 := by rw [hkPos_val]; linarith
        have h1 : (nodes kNeg) 0 < 0 := by rw [hkNeg_val]; linarith
        simp [fTil, h0, not_le.mpr h1]
  have hpoly_symm : ∀ g ∈ RadialBasis.euclideanPolySubspace 1 1,
      (fun z ↦ 1 - g (T z)) ∈ RadialBasis.euclideanPolySubspace 1 1 := fun g hg ↦ by
    have hcomp : (fun z ↦ g (T z)) ∈ RadialBasis.euclideanPolySubspace 1 1 := by
      simpa [T, sub_eq_add_neg, add_comm] using
        RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hg (-LinearMap.id)
          (EuclideanSpace.single 0 ((7 / 5 : ℝ) * h))
    exact (RadialBasis.euclideanPolySubspace 1 1).sub_mem
      (RadialBasis.const_mem_euclideanPolySubspace 1 1 1) hcomp
  obtain ⟨p, hp⟩ := exists_isDiscretePolyLeastSquares 1 1 (stencil nodes (c * h) kNeg) fTil
  let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 1 - p (T z)
  have hq : IsDiscretePolyLeastSquares 1 1 (stencil nodes (c * h) kPos) fTil q := by
    refine ⟨hpoly_symm p hp.1, fun r hr ↦ ?_⟩
    let r' : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 1 - r (T y)
    have hr'_mem : r' ∈ RadialBasis.euclideanPolySubspace 1 1 := hpoly_symm r hr
    rw [hS_img, Finset.sum_image hT_inj.injOn, Finset.sum_image hT_inj.injOn]
    have hL : ∑ y ∈ stencil nodes (c * h) kNeg, (fTil (T y) - q (T y)) ^ 2 =
        ∑ y ∈ stencil nodes (c * h) kNeg, (fTil y - p y) ^ 2 :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [hfTil_symm y hy]; dsimp only [q]; rw [hT_invol]; ring
    have hR : ∑ y ∈ stencil nodes (c * h) kNeg, (fTil (T y) - r (T y)) ^ 2 =
        ∑ y ∈ stencil nodes (c * h) kNeg, (fTil y - r' y) ^ 2 :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [hfTil_symm y hy]; dsimp only [r']; ring
    rw [hL, hR]
    exact hp.2 r' hr'_mem
  refine ⟨hkNeg_val, hkPos_val, hout, ?_⟩
  rw [smoothnessIndicator_def, smoothnessIndicator_def,
    smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hp,
    smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hq, hS_img,
    Finset.card_image_of_injective _ hT_inj, Finset.sum_image hT_inj.injOn]
  congr 1
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [hfTil_symm y hy]; dsimp only [q]; rw [hT_invol]
    rw [show 1 - fTil y - (1 - p y) = -(fTil y - p y) by ring, abs_neg]

/-- Replacing ball diameter $h(1 + \varepsilon_0)$ by radius $h(1 + \varepsilon_0)$ leaves
$(D^+ \cap B(\mathbf{x}_0, c h)) \cap \chi_N = \emptyset$ on shifted quasi-uniform 1D grids
even though $D^+ \cap B(\mathbf{x}_0, c h)$ contains an open ball of diameter
$h(1 + \varepsilon_0)$; by stencil reflection symmetry, the two active smoothness indicators agree
and the WENO-Shepard error remains $O(1)$ simultaneously for every $\varepsilon > 0$ and every
exponent $t \in \mathbb{R}$ as $h \to 0^+$. -/
theorem counterexample_teo3new_diameter_vs_radius :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-2 : ℝ) 2}
    let γ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let fTil : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if 0 ≤ γ x then 1 else 0
    let c : ℝ := 5 / 2
    let ε₀ : ℝ := 1 / 10
    let ω : ℝ → ℝ := wendlandW2 (2 / 5)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ ContDiff ℝ (⊤ : ℕ∞) γ ∧
      (∀ r ≥ 0, 0 ≤ ω r) ∧ AntitoneOn ω (Set.Ici 0) ∧
      (∀ r ≥ c, ω r = 0) ∧ 0 < ω (c - ε₀) ∧
      ∀ (C : ℝ) {h₀ : ℝ}, 0 < h₀ →
        ∃ (N : ℕ) (nodes : Fin N → EuclideanSpace ℝ (Fin 1))
          (x₀ zMid : EuclideanSpace ℝ (Fin 1)),
          let h := Metric.fillDistance (Set.range nodes) Ω
          let ind := smoothnessIndicator nodes (c * h) fTil
          let DPlus : Set (EuclideanSpace ℝ (Fin 1)) := {z ∈ Ω | c * h ≤ γ z}
          Function.Injective nodes ∧ (∀ j, nodes j ∈ Ω) ∧ (∀ j, γ (nodes j) ≠ 0) ∧
            0 < h ∧ h < h₀ ∧ Metric.separationRadius (Set.range nodes) = h ∧
            (∀ z ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) z) ∧
            x₀ ∈ Ω ∧ 0 ≤ γ x₀ ∧ Metric.infDist x₀ {z | γ z = 0} = h * (1 + ε₀) ∧
            Metric.ball zMid (h * (1 + ε₀) / 2) ⊆ DPlus ∩ Metric.ball x₀ (c * h) ∧
            (DPlus ∩ Metric.ball x₀ (c * h)) ∩ Set.range nodes = ∅ ∧
            ∀ {eps : ℝ}, 0 < eps → ∀ (t : ℝ),
              C * h < |fTil x₀ - wenoShepardInterp ω h nodes ind eps t fTil x₀| := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-2 : ℝ) 2}
  let γ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let fTil : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if 0 ≤ γ x then 1 else 0
  let c : ℝ := 5 / 2
  let ε₀ : ℝ := 1 / 10
  let ω : ℝ → ℝ := wendlandW2 (2 / 5)
  have hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r := fun r hr ↦ wendlandW2_nonneg (by norm_num) hr
  have hω_anti : AntitoneOn ω (Set.Ici 0) := wendlandW2_antitoneOn (by norm_num)
  have hω_supp : ∀ r ≥ c, ω r = 0 := fun r hr ↦ by
    dsimp only [c] at hr; exact wendlandW2_of_one_le (by linarith)
  have hω_pos_ce : 0 < ω (c - ε₀) :=
    wendlandW2_pos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hΩ_open, hΩ_bdd, hΩ_conv, _, _, _, _⟩ := grid1D_props (m := 4) le_rfl
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
    ({ toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 } :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  refine ⟨hΩ_open, hΩ_bdd, hΩ_conv, hγ_cd, hω_nonneg, hω_anti, hω_supp, hω_pos_ce, ?_⟩
  intro C h₀ hh₀
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (4 : ℝ) (max (1 / h₀) (7 * max C 0)))
  have hm4 : 4 ≤ m := Nat.le_of_lt (by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hm_gt)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_inv_lt : 1 / (m : ℝ) < h₀ :=
    (one_div_lt hh₀ hm_pos).mp (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm_gt)
  have hm_err : max C 0 * (1 / (m : ℝ)) < 1 / 7 := by
    have h2 : 7 * max C 0 < m :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm_gt
    rw [mul_one_div, div_lt_iff₀ hm_pos]; linarith
  obtain ⟨hinj, hmem, hne0, hfill, hsep⟩ := shiftedGrid1D_props hm4
  set h : ℝ := 4 / (4 * (m : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hh_le : h ≤ 4 / 17 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hh_le_inv : h ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
  have hh_lt : h < h₀ := hh_le_inv.trans_lt hm_inv_lt
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
  have hsum_pos : ∀ z ∈ Ω, 0 < ∑ j : Fin (2 * m + 1), shiftedWeight ω h (shiftedGrid1D m j) z :=
    sum_shiftedWeight_pos_nonneg_on hΩ_bdd ⟨0, h0_mem⟩ hfill.symm hh_pos hω_nonneg
      fun r hr ↦ wendlandW2_pos (by norm_num) hr.1 (by linarith [hr.2])
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((11 / 10 : ℝ) * h)
  let zMid : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((61 / 20 : ℝ) * h)
  have hx₀_mem : x₀ ∈ Ω := by simp [Ω, x₀]; constructor <;> linarith
  have hx₀_nonneg : 0 ≤ x₀ 0 := by
    rw [show x₀ 0 = (11 / 10 : ℝ) * h by simp [x₀]]; positivity
  have hinf_x₀ : Metric.infDist x₀ {z | γ z = 0} = h * (1 + ε₀) := by
    have hzero : {z : EuclideanSpace ℝ (Fin 1) | γ z = 0} = {0} := by
      ext z; simp [γ, PiLp.ext_iff]
    rw [hzero, Metric.infDist_singleton, dist_fin_one]
    simp only [x₀, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply, sub_zero,
      abs_of_pos (by positivity : 0 < (11 / 10 : ℝ) * h), ε₀]; ring
  have hball_sub : Metric.ball zMid (h * (1 + ε₀) / 2) ⊆
      {z ∈ Ω | c * h ≤ γ z} ∩ Metric.ball x₀ (c * h) := by
    intro y hy
    rw [Metric.mem_ball, dist_fin_one] at hy
    have hzMid0 : zMid 0 = (61 / 20 : ℝ) * h := by simp [zMid]
    have hr_eq : h * (1 + ε₀) / 2 = (11 / 20 : ℝ) * h := by dsimp [ε₀]; ring
    rw [hzMid0, hr_eq] at hy
    have hy_bounds := abs_lt.mp hy
    refine ⟨⟨⟨by linarith, by linarith⟩, by dsimp only [γ, c]; linarith⟩, ?_⟩
    rw [Metric.mem_ball, dist_fin_one, show x₀ 0 = (11 / 10 : ℝ) * h by simp [x₀]]
    dsimp only [c]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hempty : ({z ∈ Ω | c * h ≤ γ z} ∩ Metric.ball x₀ (c * h)) ∩
      Set.range (shiftedGrid1D m) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨⟨_, hγy⟩, hyB⟩, j, rfl⟩
    rw [Metric.mem_ball, dist_fin_one] at hyB
    rw [show γ (shiftedGrid1D m j) = (shiftedGrid1D m j) 0 from rfl, shiftedGrid1D_coord] at hγy
    have hhi : (shiftedGrid1D m j) 0 - (11 / 10 : ℝ) * h < (5 / 2 : ℝ) * h := by
      rw [show x₀ 0 = (11 / 10 : ℝ) * h by simp [x₀]] at hyB
      dsimp only [c] at hyB; exact (abs_lt.mp hyB).2
    rw [shiftedGrid1D_coord] at hhi
    have hloR : (25 : ℝ) ≤ ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) := by
      dsimp only [c] at hγy; nlinarith [show 0 < h / 10 by positivity]
    have hhiR : ((20 * (j : ℤ) - 20 * (m : ℤ) - 3 : ℤ) : ℝ) < 36 := by
      nlinarith [show 0 < h / 10 by positivity]
    have hloZ : (25 : ℤ) ≤ 20 * (j : ℤ) - 20 * (m : ℤ) - 3 := by exact_mod_cast hloR
    have hhiZ : 20 * (j : ℤ) - 20 * (m : ℤ) - 3 < 36 := by exact_mod_cast hhiR
    omega
  obtain ⟨hkNeg_val, hkPos_val, hout, hind_eq⟩ := shiftedGrid1D_stencil_symm hm4
  let kNeg : Fin (2 * m + 1) := ⟨m, by omega⟩
  let kPos : Fin (2 * m + 1) := ⟨m + 1, by omega⟩
  have hne_knp : kNeg ≠ kPos := Fin.ne_of_val_ne (by dsimp [kNeg, kPos]; omega)
  have hsum_two : ∀ (g : Fin (2 * m + 1) → ℝ),
      (∀ j, j ≠ kNeg → j ≠ kPos → g j = 0) →
      ∑ j : Fin (2 * m + 1), g j = g kNeg + g kPos := fun g hg ↦ by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ kNeg),
      ← Finset.add_sum_erase (Finset.univ.erase kNeg) g
        (Finset.mem_erase.mpr ⟨hne_knp.symm, Finset.mem_univ kPos⟩),
      Finset.sum_eq_zero fun j hj ↦ ?_, add_zero]
    have hj1 := Finset.mem_erase.mp hj
    have hj2 := Finset.mem_erase.mp hj1.2
    exact hg j hj2.1 hj1.1
  have hw_kNeg : shiftedWeight ω h (shiftedGrid1D m kNeg) x₀ = 1185921 / 9765625 := by
    rw [shiftedWeight_def, norm_fin_one, PiLp.sub_apply, hkNeg_val,
      show x₀ 0 = (11 / 10 : ℝ) * h by simp [x₀],
      show -(3 / 10 : ℝ) * h - (11 / 10 : ℝ) * h = -(7 / 5 : ℝ) * h by ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 5), abs_of_pos hh_pos,
      show (7 / 5 : ℝ) * h / h = 7 / 5 by field_simp]
    dsimp only [ω]; rw [wendlandW2_def]; norm_num
  have hw_kPos : shiftedWeight ω h (shiftedGrid1D m kPos) x₀ = 6385729 / 9765625 := by
    rw [shiftedWeight_def, norm_fin_one, PiLp.sub_apply, hkPos_val,
      show x₀ 0 = (11 / 10 : ℝ) * h by simp [x₀],
      show (17 / 10 : ℝ) * h - (11 / 10 : ℝ) * h = (3 / 5 : ℝ) * h by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5), abs_of_pos hh_pos,
      show (3 / 5 : ℝ) * h / h = 3 / 5 by field_simp]
    dsimp only [ω]; rw [wendlandW2_def]; norm_num
  have hw_zero : ∀ j, j ≠ kNeg → j ≠ kPos →
      shiftedWeight ω h (shiftedGrid1D m j) x₀ = 0 := fun j hj1 hj2 ↦ by
    rw [shiftedWeight_def]
    exact hω_supp _ ((le_div_iff₀ hh_pos).mpr (hout j hj1 hj2))
  have hC_lt : C * h < 1 / 7 := by
    calc C * h ≤ max C 0 * h := mul_le_mul_of_nonneg_right (le_max_left C 0) hh_pos.le
      _ ≤ max C 0 * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hh_le_inv (le_max_right C 0)
      _ < 1 / 7 := hm_err
  refine ⟨2 * m + 1, shiftedGrid1D m, x₀, zMid, hinj, hmem, hne0, ?_, ?_, ?_, ?_, hx₀_mem,
    hx₀_nonneg, ?_, ?_, ?_, ?_⟩
  · rw [hfill]; exact hh_pos
  · rw [hfill]; exact hh_lt
  · rw [hfill, hsep]
  · rw [hfill]; exact hsum_pos
  · rw [hfill]; exact hinf_x₀
  · rw [hfill]; exact hball_sub
  · rw [hfill]; exact hempty
  · intro eps heps t
    rw [hfill]
    let ind := smoothnessIndicator (shiftedGrid1D m) (c * h) fTil
    have hind_pos : ∀ j, 0 < eps + ind j := fun j ↦
      lt_of_lt_of_le heps (le_add_of_nonneg_right (smoothnessIndicator_nonneg _ _ _ j))
    have hind_np : ind kNeg = ind kPos := hind_eq
    have hsum_x₀ : 0 < ∑ j : Fin (2 * m + 1), shiftedWeight ω h (shiftedGrid1D m j) x₀ :=
      hsum_pos x₀ hx₀_mem
    let u : ℝ := (eps + ind kNeg) ^ t
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (hind_pos kNeg) t
    have hden_eq : ∑ j : Fin (2 * m + 1),
        shiftedWeight ω h (shiftedGrid1D m j) x₀ / (eps + ind j) ^ t =
        (7571650 / 9765625 : ℝ) / u := by
      rw [hsum_two _ fun j hj1 hj2 ↦ by rw [hw_zero j hj1 hj2, zero_div]]
      rw [hw_kNeg, hw_kPos, show (eps + ind kNeg) ^ t = u from rfl,
        show (eps + ind kPos) ^ t = u from congrArg (· ^ t) (congrArg (eps + ·) hind_np.symm)]
      ring
    have hweno_kPos : wenoWeight ω h (shiftedGrid1D m) ind eps t kPos x₀ = 6385729 / 7571650 := by
      rw [wenoWeight_eq_shiftedWeight_div ω h (shiftedGrid1D m) ind eps t kPos x₀ hsum_x₀ hind_pos,
        hden_eq, hw_kPos, show (eps + ind kPos) ^ t = u from
          congrArg (· ^ t) (congrArg (eps + ·) hind_np.symm)]
      field_simp
    have hweno_zero : ∀ j, j ≠ kNeg → j ≠ kPos →
        wenoWeight ω h (shiftedGrid1D m) ind eps t j x₀ = 0 := fun j hj1 hj2 ↦
      wenoWeight_eq_zero_of_shiftedWeight_eq_zero _ _ _ _ _ _ _ _ (hw_zero j hj1 hj2)
    have hfNeg : fTil (shiftedGrid1D m kNeg) = 0 := by
      have hlt : (shiftedGrid1D m kNeg) 0 < 0 := by rw [hkNeg_val]; linarith
      simp [fTil, γ, not_le.mpr hlt]
    have hfPos : fTil (shiftedGrid1D m kPos) = 1 := by
      have hle : 0 ≤ (shiftedGrid1D m kPos) 0 := by rw [hkPos_val]; linarith
      simp [fTil, γ, hle]
    have hfx₀ : fTil x₀ = 1 := by simp [fTil, γ, hx₀_nonneg]
    have hinterp : wenoShepardInterp ω h (shiftedGrid1D m) ind eps t fTil x₀ =
        6385729 / 7571650 := by
      rw [wenoShepardInterp_def, hsum_two _ fun j hj1 hj2 ↦ by
          rw [hweno_zero j hj1 hj2, zero_mul]]
      rw [hfNeg, mul_zero, zero_add, hweno_kPos, hfPos, mul_one]
    change C * h < |fTil x₀ - wenoShepardInterp ω h (shiftedGrid1D m) ind eps t fTil x₀|
    rw [hfx₀, hinterp, show (1 : ℝ) - 6385729 / 7571650 = 1185921 / 7571650 by norm_num,
      abs_of_pos (by norm_num)]
    linarith

/-- Holding $\varepsilon > 0$ fixed (such as $\varepsilon = 10^{-14}$) rather than scaling
$\varepsilon = O(h^2)$ leaves $(\varepsilon + I_i)^{-t} = \varepsilon^{-t}$ bounded on active
smooth 3-node stencils in $D^+ \cap B(\mathbf{x}_0, c h)$ with $I_i = 0$, so the WENO-Shepard error
at $\mathbf{x}_0$ near $\Gamma$ stays $O(1)$ as $h \to 0^+$. -/
theorem counterexample_teo3new_fixed_eps :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-2 : ℝ) 2}
    let γ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let fTil : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if 0 ≤ γ x then 1 else 0
    let c : ℝ := 4
    let ε₀ : ℝ := 1 / 2
    let ω : ℝ → ℝ := wendlandW2 (1 / 4)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ ContDiff ℝ (⊤ : ℕ∞) γ ∧
      (∀ r ≥ 0, 0 ≤ ω r) ∧ AntitoneOn ω (Set.Ici 0) ∧
      (∀ r ≥ c, ω r = 0) ∧ 0 < ω (c - ε₀) ∧
      ∀ {eps : ℝ}, 0 < eps → ∀ (C : ℝ) {h₀ : ℝ}, 0 < h₀ →
        ∃ (N : ℕ) (nodes : Fin N → EuclideanSpace ℝ (Fin 1))
          (kSmooth : Fin N) (x₀ : EuclideanSpace ℝ (Fin 1)),
          let h := Metric.fillDistance (Set.range nodes) Ω
          let ind := smoothnessIndicator nodes (c * h) fTil
          Function.Injective nodes ∧ (∀ j, nodes j ∈ Ω) ∧
            0 < h ∧ h < h₀ ∧ Metric.separationRadius (Set.range nodes) = h ∧
            (∀ z ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) z) ∧
            x₀ ∈ Ω ∧ 0 ≤ γ x₀ ∧ Metric.infDist x₀ {z | γ z = 0} = h * (1 + ε₀) ∧
            c * h ≤ γ (nodes kSmooth) ∧ nodes kSmooth ∈ Metric.ball x₀ (c * h) ∧
            (stencil nodes (c * h) kSmooth).card = 3 ∧ ind kSmooth = 0 ∧
            C * h < |fTil x₀ - wenoShepardInterp ω h nodes ind eps 4 fTil x₀| := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-2 : ℝ) 2}
  let γ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let fTil : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if 0 ≤ γ x then 1 else 0
  let c : ℝ := 4
  let ε₀ : ℝ := 1 / 2
  let ω : ℝ → ℝ := wendlandW2 (1 / 4)
  have hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r := fun r hr ↦ wendlandW2_nonneg (by norm_num) hr
  have hω_anti : AntitoneOn ω (Set.Ici 0) := wendlandW2_antitoneOn (by norm_num)
  have hω_supp : ∀ r ≥ c, ω r = 0 := fun r hr ↦ by
    dsimp only [c] at hr; exact wendlandW2_of_one_le (by linarith)
  have hω_pos_ce : 0 < ω (c - ε₀) :=
    wendlandW2_pos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hΩ_open, hΩ_bdd, hΩ_conv, _, _, _, _⟩ := grid1D_props (m := 4) le_rfl
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
    ({ toFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 } :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  refine ⟨hΩ_open, hΩ_bdd, hΩ_conv, hγ_cd, hω_nonneg, hω_anti, hω_supp, hω_pos_ce, ?_⟩
  intro eps heps C h₀ hh₀
  let E₁ : ℝ := (567 / 8192 : ℝ) * eps ^ (4 : ℝ) / (4 * (eps + 1) ^ (4 : ℝ))
  have hE₁_pos : 0 < E₁ := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (4 : ℝ) (max (1 / h₀) (max C 0 / E₁)))
  have hm4R : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hm4 : 4 ≤ m := Nat.le_of_lt (by exact_mod_cast hm4R)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_inv_lt : 1 / (m : ℝ) < h₀ :=
    (one_div_lt hh₀ hm_pos).mp (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm_gt)
  have hm_err : max C 0 * (1 / (m : ℝ)) < E₁ := by
    have h2 : max C 0 < m * E₁ :=
      (div_lt_iff₀ hE₁_pos).mp (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm_gt)
    calc max C 0 * (1 / (m : ℝ)) = max C 0 / m := by ring
      _ < E₁ := (div_lt_iff₀ hm_pos).mpr (by simpa [mul_comm] using h2)
  obtain ⟨_, _, _, hinj, hmem, hfill, hsep⟩ := grid1D_props hm4
  set h : ℝ := 1 / (2 * (m : ℝ))
  have hh_pos : 0 < h := by positivity
  have hh_le8 : h ≤ 1 / 8 := by
    have hm4R' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hh_lt : h < h₀ := by
    have hle1 : h ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
    exact hle1.trans_lt hm_inv_lt
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
  have hsum_pos : ∀ z ∈ Ω, 0 < ∑ j : Fin (4 * m), shiftedWeight ω h (grid1D m j) z :=
    sum_shiftedWeight_pos_nonneg_on hΩ_bdd ⟨0, h0_mem⟩ hfill.symm hh_pos hω_nonneg
      fun r hr ↦ wendlandW2_pos (by norm_num) hr.1 (by linarith [hr.2])
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((3 / 2 : ℝ) * h)
  have hx₀_mem : x₀ ∈ Ω := by simp [Ω, x₀]; constructor <;> linarith
  have hx₀_nonneg : 0 ≤ x₀ 0 := by
    rw [show x₀ 0 = (3 / 2 : ℝ) * h by simp [x₀]]; positivity
  have hinf_x₀ : Metric.infDist x₀ {z | γ z = 0} = h * (1 + ε₀) := by
    have hzero : {z : EuclideanSpace ℝ (Fin 1) | γ z = 0} = {0} := by
      ext z; simp [γ, PiLp.ext_iff]
    rw [hzero, Metric.infDist_singleton, dist_fin_one]
    simp only [x₀, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply, sub_zero,
      abs_of_pos (by positivity : 0 < (3 / 2 : ℝ) * h), ε₀]; ring
  let kNeg : Fin (4 * m) := ⟨2 * m - 1, by omega⟩
  let kZero : Fin (4 * m) := ⟨2 * m, by omega⟩
  let kOne : Fin (4 * m) := ⟨2 * m + 1, by omega⟩
  let kSmooth : Fin (4 * m) := ⟨2 * m + 2, by omega⟩
  let kThree : Fin (4 * m) := ⟨2 * m + 3, by omega⟩
  have hk_val : ∀ (j : ℕ) (hj : j < 4 * m),
      (grid1D m ⟨j, hj⟩) 0 = (2 * (j : ℝ) - 4 * (m : ℝ) + 1) * h := fun j hj ↦ by
    simp only [grid1D, h, PiLp.single_apply, ↓reduceIte]; push_cast; ring
  have hkNeg_val : (grid1D m kNeg) 0 = -h := by
    rw [hk_val, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hkOne_val : (grid1D m kOne) 0 = 3 * h := by rw [hk_val]; push_cast; ring
  have hkSmooth_val : (grid1D m kSmooth) 0 = 5 * h := by rw [hk_val]; push_cast; ring
  have hkThree_val : (grid1D m kThree) 0 = 7 * h := by rw [hk_val]; push_cast; ring
  have hst_eq : stencil (grid1D m) (c * h) kSmooth =
      ({kOne, kSmooth, kThree} : Finset (Fin (4 * m))).image (grid1D m) := by
    ext y; rw [mem_stencil_iff, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [norm_fin_one] at hk
      have hk0 : (grid1D m k) 0 = ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h := by
        simp [grid1D, h]
      have habs : |((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) - 5| * h < 4 * h := by
        rw [show (grid1D m k - grid1D m kSmooth) 0 =
            (((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) - 5) * h by
          rw [PiLp.sub_apply, hk0, hkSmooth_val]; ring, abs_mul, abs_of_pos hh_pos] at hk
        dsimp only [c] at hk; exact hk
      have habsR := abs_lt.mp (lt_of_mul_lt_mul_right habs hh_pos.le)
      have hloR : (1 : ℝ) < ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) := by linarith [habsR.1]
      have hhiR : ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) < 9 := by linarith [habsR.2]
      have hloZ : (1 : ℤ) < 2 * (k : ℤ) - 4 * (m : ℤ) + 1 := by exact_mod_cast hloR
      have hhiZ : 2 * (k : ℤ) - 4 * (m : ℤ) + 1 < 9 := by exact_mod_cast hhiR
      have hcases : (k : ℕ) = 2 * m + 1 ∨ (k : ℕ) = 2 * m + 2 ∨ (k : ℕ) = 2 * m + 3 := by omega
      rcases hcases with h1 | h1 | h1
      · exact ⟨kOne, Finset.mem_insert_self _ _, congrArg (grid1D m) (Fin.ext h1.symm)⟩
      · exact ⟨kSmooth, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          congrArg (grid1D m) (Fin.ext h1.symm)⟩
      · exact ⟨kThree, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr rfl)), congrArg (grid1D m) (Fin.ext h1.symm)⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, ?_, rfl⟩
      rw [norm_fin_one]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [PiLp.sub_apply, hkOne_val, hkSmooth_val, show 3 * h - 5 * h = -(2 * h) by ring,
          abs_neg, abs_of_pos (by positivity)]
        dsimp only [c]; linarith
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · simp only [sub_self, PiLp.zero_apply, abs_zero]; dsimp only [c]; positivity
        · rw [Finset.mem_singleton.mp hk, PiLp.sub_apply, hkThree_val, hkSmooth_val,
            show 7 * h - 5 * h = 2 * h by ring, abs_of_pos (by positivity)]
          dsimp only [c]; linarith
  have hst_card : (stencil (grid1D m) (c * h) kSmooth).card = 3 := by
    rw [hst_eq, Finset.card_image_of_injOn hinj.injOn]
    have h12 : kOne ≠ kSmooth := Fin.ne_of_val_ne (by dsimp [kOne, kSmooth]; omega)
    have h13 : kOne ≠ kThree := Fin.ne_of_val_ne (by dsimp [kOne, kThree]; omega)
    have h23 : kSmooth ≠ kThree := Fin.ne_of_val_ne (by dsimp [kSmooth, kThree]; omega)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hind_smooth : smoothnessIndicator (grid1D m) (c * h) fTil kSmooth = 0 := by
    let p1 : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    have hp1_mem : p1 ∈ RadialBasis.euclideanPolySubspace 1 1 :=
      RadialBasis.const_mem_euclideanPolySubspace 1 1 1
    have hp1_eq : ∀ y ∈ stencil (grid1D m) (c * h) kSmooth, fTil y = p1 y := fun y hy ↦ by
      rw [hst_eq, Finset.mem_image] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      have hy_pos : 0 ≤ (grid1D m k) 0 := by
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [hkOne_val]; positivity
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · rw [hkSmooth_val]; positivity
          · rw [Finset.mem_singleton.mp hk, hkThree_val]; positivity
      simp [fTil, γ, p1, hy_pos]
    have hls : IsDiscretePolyLeastSquares 1 1 (stencil (grid1D m) (c * h) kSmooth) fTil p1 :=
      ⟨hp1_mem, fun q _ ↦ by
        rw [Finset.sum_eq_zero fun y hy ↦ by rw [hp1_eq y hy, sub_self, sq_eq_zero_iff]]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
    rw [smoothnessIndicator_def, smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hls,
      Finset.sum_eq_zero fun y hy ↦ by rw [hp1_eq y hy, sub_self, abs_zero], mul_zero]
  have hw₀_eq : shiftedWeight ω h (grid1D m kNeg) x₀ = 567 / 8192 := by
    rw [shiftedWeight_def, norm_fin_one, show (grid1D m kNeg - x₀) 0 = -(5 / 2 : ℝ) * h by
        simp [x₀, hkNeg_val]; ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
      abs_of_pos hh_pos, show (5 / 2 : ℝ) * h / h = 5 / 2 by field_simp]
    dsimp only [ω]; rw [wendlandW2_def]; norm_num
  let S_act : Finset (Fin (4 * m)) := {kNeg, kZero, kOne, kSmooth}
  have hS_act : ∀ k : Fin (4 * m), ‖grid1D m k - x₀‖ < c * h → k ∈ S_act := by
    intro k hk
    rw [norm_fin_one] at hk
    have hk0 : (grid1D m k) 0 = ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) * h := by
      simp [grid1D, h]
    have habs : |((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) - 3 / 2| * h < 4 * h := by
      rw [show (grid1D m k - x₀) 0 =
          (((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) - 3 / 2) * h by
        simp [x₀, hk0]; ring, abs_mul, abs_of_pos hh_pos] at hk
      dsimp only [c] at hk; exact hk
    have habsR := abs_lt.mp (lt_of_mul_lt_mul_right habs hh_pos.le)
    have hloR : (-3 : ℝ) < ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) := by linarith [habsR.1]
    have hhiR : ((2 * (k : ℤ) - 4 * (m : ℤ) + 1 : ℤ) : ℝ) < 6 := by linarith [habsR.2]
    have hloZ : (-3 : ℤ) < 2 * (k : ℤ) - 4 * (m : ℤ) + 1 := by exact_mod_cast hloR
    have hhiZ : 2 * (k : ℤ) - 4 * (m : ℤ) + 1 < 6 := by exact_mod_cast hhiR
    have hcases : (k : ℕ) = 2 * m - 1 ∨ (k : ℕ) = 2 * m ∨
        (k : ℕ) = 2 * m + 1 ∨ (k : ℕ) = 2 * m + 2 := by omega
    rcases hcases with h1 | h1 | h1 | h1
    · rw [show k = kNeg from Fin.ext h1]
      exact Finset.mem_insert_self kNeg {kZero, kOne, kSmooth}
    · rw [show k = kZero from Fin.ext h1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self kZero {kOne, kSmooth})
    · rw [show k = kOne from Fin.ext h1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self kOne {kSmooth}))
    · rw [show k = kSmooth from Fin.ext h1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self kSmooth)))
  have hω_le1 : ∀ r ≥ 0, ω r ≤ 1 := fun r hr ↦ by
    rw [← wendlandW2_zero (1 / 4)]
    exact hω_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  obtain ⟨_, herr⟩ := grid1D_weno_err_ge hm4 (by norm_num : (0 : ℝ) < 4) hω_nonneg hω_le1
    hω_supp heps x₀ hx₀_nonneg kNeg (by rw [hkNeg_val]; linarith) S_act hS_act
    (by norm_num) (le_of_eq hw₀_eq.symm)
  have hcard_le : (S_act.card : ℝ) ≤ 4 := by
    have h4 : S_act.card ≤ 4 := by
      calc S_act.card ≤ ({kZero, kOne, kSmooth} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
        _ = 4 := rfl
    exact_mod_cast h4
  have hE₁_le : E₁ ≤ (567 / 8192 : ℝ) * eps ^ (4 : ℝ) /
      ((S_act.card : ℝ) * (eps + 1) ^ (4 : ℝ)) := by
    have hcard_pos : (0 : ℝ) < S_act.card := by positivity
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  have hC_lt : C * h < E₁ := by
    have hle1 : h ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
    calc C * h ≤ max C 0 * h := mul_le_mul_of_nonneg_right (le_max_left C 0) hh_pos.le
      _ ≤ max C 0 * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hle1 (le_max_right C 0)
      _ < E₁ := hm_err
  refine ⟨4 * m, grid1D m, kSmooth, x₀, hinj, hmem, ?_, ?_, ?_, ?_, hx₀_mem,
    hx₀_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfill]; exact hh_pos
  · rw [hfill]; exact hh_lt
  · rw [hfill, hsep]
  · rw [hfill]; exact hsum_pos
  · rw [hfill]; exact hinf_x₀
  · rw [hfill, hkSmooth_val]; linarith
  · rw [hfill, Metric.mem_ball, dist_fin_one, hkSmooth_val]
    simp only [x₀, PiLp.single_apply, ↓reduceIte]
    rw [show 5 * h - 3 / 2 * h = (7 / 2 : ℝ) * h by ring, abs_of_pos (by positivity)]; linarith
  · rw [hfill]; exact hst_card
  · rw [hfill]; exact hind_smooth
  · rw [hfill]; exact (hC_lt.trans_le hE₁_le).trans_le herr

private noncomputable def cellGrid2D (m : ℕ) (k : Fin (m * m)) : EuclideanSpace ℝ (Fin 2) :=
  let ab := finProdFinEquiv.symm k
  !₂[(2 * (ab.1 : ℝ) + 1) / (m : ℝ), (2 * (ab.2 : ℝ) + 1) / (m : ℝ)]

private lemma exists_cellCoord_dist_le {m : ℕ} (hm : 0 < m) {t : ℝ} (ht0 : 0 < t)
    (ht2 : t < 2) :
    ∃ a : Fin m, |t - (2 * (a : ℝ) + 1) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let q : ℤ := ⌊(m : ℝ) * t / 2⌋
  have hq_nonneg : 0 ≤ q := Int.floor_nonneg.mpr (by positivity)
  have hq_le : (q : ℝ) ≤ (m : ℝ) * t / 2 := Int.floor_le _
  have hq_ltR : (q : ℝ) < m := by linarith [show (m : ℝ) * t / 2 < m by nlinarith]
  have hq_lt : q < m := by exact_mod_cast hq_ltR
  refine ⟨⟨q.toNat, by omega⟩, ?_⟩
  have ha_eq : ((q.toNat : ℕ) : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq_nonneg
  rw [ha_eq]
  have hlt_add : (m : ℝ) * t / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
  rw [show t - (2 * (q : ℝ) + 1) / (m : ℝ) = ((m : ℝ) * t - (2 * (q : ℝ) + 1)) / m by
    field_simp, abs_div, abs_of_pos hmR]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hmR.le

private lemma cellGrid2D_props {m : ℕ} (hm : 2 ≤ m) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | z 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 2}
    let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 * z 0 - z 1
    let h : ℝ := Real.sqrt 2 / (m : ℝ)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      Function.Injective (cellGrid2D m) ∧ (∀ j, cellGrid2D m j ∈ Ω) ∧
      (∀ j, γ (cellGrid2D m j) ≠ 0) ∧
      Metric.fillDistance (Set.range (cellGrid2D m)) Ω = h ∧
      Metric.separationRadius (Set.range (cellGrid2D m)) = 1 / (m : ℝ) := by
  intro Ω γ h
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
      fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 < 4 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    exact (sq_lt_sq₀ (norm_nonneg z) (by positivity)).mp hsq
  have hΩ_conv : Convex ℝ Ω := by
    let L0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ z 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let L1 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ z 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ((convex_Ioo (0 : ℝ) 2).linear_preimage L0).inter
      ((convex_Ioo (0 : ℝ) 2).linear_preimage L1)
  have hinj : Function.Injective (cellGrid2D m) := fun j₁ j₂ hj ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hj
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hj
    simp only [cellGrid2D, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have ha0 : (2 * ((finProdFinEquiv.symm j₁).1 : ℝ) + 1) =
        2 * ((finProdFinEquiv.symm j₂).1 : ℝ) + 1 := (div_left_inj₀ hmR.ne').mp h0
    have ha1 : (2 * ((finProdFinEquiv.symm j₁).2 : ℝ) + 1) =
        2 * ((finProdFinEquiv.symm j₂).2 : ℝ) + 1 := (div_left_inj₀ hmR.ne').mp h1
    have hf1 : ((finProdFinEquiv.symm j₁).1 : ℕ) = (finProdFinEquiv.symm j₂).1 :=
      Nat.cast_inj.mp (by linarith : (((finProdFinEquiv.symm j₁).1 : ℕ) : ℝ) = _)
    have hf2 : ((finProdFinEquiv.symm j₁).2 : ℕ) = (finProdFinEquiv.symm j₂).2 :=
      Nat.cast_inj.mp (by linarith : (((finProdFinEquiv.symm j₁).2 : ℕ) : ℝ) = _)
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext hf1) (Fin.ext hf2))
  have hcoord_mem : ∀ k : Fin m, (2 * (k : ℝ) + 1) / (m : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := fun k ↦ by
    have hk_lt : (k : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    exact ⟨by positivity, (div_lt_iff₀ hmR).mpr (by linarith)⟩
  have hmem : ∀ j, cellGrid2D m j ∈ Ω := fun j ↦ by
    simp only [Ω, cellGrid2D, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hcoord_mem _, hcoord_mem _⟩
  have hγ_ne : ∀ j, γ (cellGrid2D m j) ≠ 0 := fun j ↦ by
    simp only [γ, cellGrid2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    have heq : 2 * ((2 * ((finProdFinEquiv.symm j).1 : ℝ) + 1) / (m : ℝ)) -
        (2 * ((finProdFinEquiv.symm j).2 : ℝ) + 1) / (m : ℝ) =
        ((4 * ((finProdFinEquiv.symm j).1 : ℤ) -
          2 * ((finProdFinEquiv.symm j).2 : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ) := by
      push_cast; ring
    rw [heq]
    exact div_ne_zero (Int.cast_ne_zero.mpr (by omega)) hmR.ne'
  have hfill : Metric.fillDistance (Set.range (cellGrid2D m)) Ω = h := by
    have hsq2 : h ^ 2 = (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 2 := by
      simp only [h, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    refine le_antisymm ?_ ?_
    · have h1_mem : !₂[(1 : ℝ), 1] ∈ Ω := by simp [Ω]
      refine (Metric.fillDistance_le_iff ⟨!₂[(1 : ℝ), 1], h1_mem⟩ hΩ_bdd).mpr fun z hz ↦ ?_
      obtain ⟨a, ha⟩ := exists_cellCoord_dist_le hm_pos hz.1.1 hz.1.2
      obtain ⟨b, hb⟩ := exists_cellCoord_dist_le hm_pos hz.2.1 hz.2.2
      let k : Fin (m * m) := finProdFinEquiv (a, b)
      have hk_eq : cellGrid2D m k = !₂[(2 * (a : ℝ) + 1) / (m : ℝ),
          (2 * (b : ℝ) + 1) / (m : ℝ)] := by simp [cellGrid2D, k]
      have hdist_sq : dist z (cellGrid2D m k) ^ 2 ≤ h ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hk_eq, hsq2]
        simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) ha 2)
          (pow_le_pow_left₀ (abs_nonneg _) hb 2)
      exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self k)).trans
        ((sq_le_sq₀ dist_nonneg (by positivity)).mp hdist_sq)
    · let zStar : EuclideanSpace ℝ (Fin 2) := !₂[2 / (m : ℝ), 2 / (m : ℝ)]
      have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hzStar_mem : zStar ∈ Ω := by
        simp only [Ω, zStar, Set.mem_ofPred_eq, Set.mem_Ioo, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        refine ⟨⟨by positivity, (div_lt_iff₀ hmR).mpr (by linarith)⟩,
          ⟨by positivity, (div_lt_iff₀ hmR).mpr (by linarith)⟩⟩
      have hcoord_ge : ∀ q : ℕ, 1 / (m : ℝ) ≤ |2 / (m : ℝ) - (2 * (q : ℝ) + 1) / (m : ℝ)| := by
        intro q
        have heq : 2 / (m : ℝ) - (2 * (q : ℝ) + 1) / (m : ℝ) =
            ((1 - 2 * (q : ℤ) : ℤ) : ℝ) / (m : ℝ) := by push_cast; ring
        have habs : (1 : ℝ) ≤ |((1 - 2 * (q : ℤ) : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by omega : 1 - 2 * (q : ℤ) ≠ 0)
        rw [heq, abs_div, abs_of_pos hmR]
        exact div_le_div_of_nonneg_right habs hmR.le
      refine le_trans ((Metric.le_infDist ⟨cellGrid2D m ⟨0, Nat.mul_pos hm_pos hm_pos⟩,
          Set.mem_range_self _⟩).mpr ?_)
        (Metric.le_fillDistance_of_mem hΩ_bdd hzStar_mem)
      rintro _ ⟨j, rfl⟩
      have hdist_sq : h ^ 2 ≤ dist zStar (cellGrid2D m j) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hsq2]
        simp only [zStar, cellGrid2D, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (hcoord_ge _) 2)
          (pow_le_pow_left₀ (by positivity) (hcoord_ge _) 2)
      exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hdist_sq
  have hsep : Metric.separationRadius (Set.range (cellGrid2D m)) = 1 / (m : ℝ) := by
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.range (cellGrid2D m)
    let k₀₀ : Fin (m * m) := finProdFinEquiv (⟨0, hm_pos⟩, ⟨0, hm_pos⟩)
    let k₁₀ : Fin (m * m) := finProdFinEquiv (⟨1, by omega⟩, ⟨0, hm_pos⟩)
    have hk₀₀ : cellGrid2D m k₀₀ = !₂[1 / (m : ℝ), 1 / (m : ℝ)] := by simp [cellGrid2D, k₀₀]
    have hk₁₀ : cellGrid2D m k₁₀ = !₂[3 / (m : ℝ), 1 / (m : ℝ)] := by
      simp [cellGrid2D, k₁₀]; norm_num
    have hne01 : cellGrid2D m k₀₀ ≠ cellGrid2D m k₁₀ :=
      hinj.ne (finProdFinEquiv.injective.ne (by simp))
    have hdist01 : dist (cellGrid2D m k₀₀) (cellGrid2D m k₁₀) = 2 / (m : ℝ) := by
      have hsq : dist (cellGrid2D m k₀₀) (cellGrid2D m k₁₀) ^ 2 = (2 / (m : ℝ)) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hk₀₀, hk₁₀]
        simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sq_abs]
        ring
      exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
    have hcoord_sep : ∀ a b : ℕ, a ≠ b →
        (2 / (m : ℝ)) ^ 2 ≤ ((2 * (a : ℝ) + 1) / (m : ℝ) - (2 * (b : ℝ) + 1) / (m : ℝ)) ^ 2 := by
      intro a b hab
      have heq : (2 * (a : ℝ) + 1) / (m : ℝ) - (2 * (b : ℝ) + 1) / (m : ℝ) =
          (2 * ((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (m : ℝ) := by push_cast; ring
      have habs : (1 : ℝ) ≤ |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hab))
      rw [heq, div_pow, div_pow, mul_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_abs (((a : ℤ) - (b : ℤ) : ℤ) : ℝ), one_le_pow₀ (n := 2) habs]
    have hle : 2 / (m : ℝ) ≤
        sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) := by
      refine le_csInf ⟨dist (cellGrid2D m k₀₀) (cellGrid2D m k₁₀),
        ⟨(⟨cellGrid2D m k₀₀, ⟨k₀₀, rfl⟩⟩, ⟨cellGrid2D m k₁₀, ⟨k₁₀, rfl⟩⟩),
          fun heq ↦ hne01 (Subtype.ext_iff.mp heq), rfl⟩⟩ ?_
      rintro _ ⟨⟨⟨_, ⟨j₁, rfl⟩⟩, ⟨_, ⟨j₂, rfl⟩⟩⟩, hj, rfl⟩
      have hij_ne : finProdFinEquiv.symm j₁ ≠ finProdFinEquiv.symm j₂ := fun heq ↦
        hj (Subtype.ext (congrArg (cellGrid2D m) (finProdFinEquiv.symm.injective heq)))
      have hsq : (2 / (m : ℝ)) ^ 2 ≤ dist (cellGrid2D m j₁) (cellGrid2D m j₂) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [cellGrid2D, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs]
        rcases ne_or_eq (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1 with ha | ha
        · exact le_add_of_le_of_nonneg (hcoord_sep _ _ (Fin.val_ne_of_ne ha)) (sq_nonneg _)
        · have hb : (finProdFinEquiv.symm j₁).2 ≠ (finProdFinEquiv.symm j₂).2 := fun heq ↦
            hij_ne (Prod.ext ha heq)
          exact le_add_of_nonneg_of_le (sq_nonneg _) (hcoord_sep _ _ (Fin.val_ne_of_ne hb))
      exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq
    have hge : sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) ≤
        2 / (m : ℝ) :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact dist_nonneg⟩
        ⟨(⟨cellGrid2D m k₀₀, ⟨k₀₀, rfl⟩⟩, ⟨cellGrid2D m k₁₀, ⟨k₁₀, rfl⟩⟩),
          fun heq ↦ hne01 (Subtype.ext_iff.mp heq), hdist01⟩
    rw [Metric.separationRadius_def, le_antisymm hge hle]; ring
  exact ⟨hΩ_open, hΩ_bdd, hΩ_conv, hinj, hmem, hγ_ne, hfill, hsep⟩

/-- On the bounded open convex domain $\Omega = (0, 2)^2 \subset \mathbb{R}^2$ with smooth
interface $\gamma(x, y) = 2 x - y$ and support factor $c = 2$, cell-centered $m \times m$ grids
with fill distance $h = \sqrt{2} / m \to 0^+$ and separation radius $h / \sqrt{2}$ have a corner
stencil of cardinality $2 + 1 = 3$ crossing $\gamma = 0$ on which the piecewise constant jump
function agrees with an affine polynomial, yielding smoothness indicator $I_{i_0} = 0$. -/
theorem counterexample_P2_low_card_stencil :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | z 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 2}
    let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 * z 0 - z 1
    let fTil : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if 0 ≤ γ z then 1 else 0
    let c : ℝ := 2
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ ContDiff ℝ (⊤ : ℕ∞) γ ∧
      ∀ {h₀ : ℝ}, 0 < h₀ →
        ∃ (N : ℕ) (nodes : Fin N → EuclideanSpace ℝ (Fin 2))
          (i₀ iPos iNeg : Fin N),
          let h := Metric.fillDistance (Set.range nodes) Ω
          Function.Injective nodes ∧ (∀ j, nodes j ∈ Ω) ∧ (∀ j, γ (nodes j) ≠ 0) ∧
            0 < h ∧ h < h₀ ∧
            Metric.separationRadius (Set.range nodes) = h / Real.sqrt 2 ∧
            nodes iPos ∈ stencil nodes (c * h) i₀ ∧
            nodes iNeg ∈ stencil nodes (c * h) i₀ ∧
            0 < γ (nodes i₀) ∧ 0 < γ (nodes iPos) ∧ γ (nodes iNeg) < 0 ∧
            (stencil nodes (c * h) i₀).card = 2 + 1 ∧
            smoothnessIndicator nodes (c * h) fTil i₀ = 0 := by
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 2}
  let γ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 * z 0 - z 1
  let fTil : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if 0 ≤ γ z then 1 else 0
  let c : ℝ := 2
  obtain ⟨hΩ_open, hΩ_bdd, hΩ_conv, _, _, _, _, _⟩ := cellGrid2D_props (m := 2) le_rfl
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (((2 : ℝ) • L0) - L1).contDiff
  refine ⟨hΩ_open, hΩ_bdd, hΩ_conv, hγ_cd, ?_⟩
  intro h₀ hh₀
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (2 : ℝ) (Real.sqrt 2 / h₀))
  have hm2 : 2 ≤ m := Nat.le_of_lt (by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hm_gt)
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hh_lt : Real.sqrt 2 / (m : ℝ) < h₀ := by
    rw [div_lt_iff₀ hmR]
    have hlt : Real.sqrt 2 / h₀ < m := lt_of_le_of_lt (le_max_right _ _) hm_gt
    nlinarith [(div_lt_iff₀ hh₀).mp hlt]
  obtain ⟨_, _, _, hinj, hmem, hγ_ne, hfill, hsep⟩ := cellGrid2D_props hm2
  set h : ℝ := Real.sqrt 2 / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  let i₀ : Fin (m * m) := finProdFinEquiv (⟨0, hm_pos⟩, ⟨0, hm_pos⟩)
  let iPos : Fin (m * m) := finProdFinEquiv (⟨1, by omega⟩, ⟨0, hm_pos⟩)
  let iNeg : Fin (m * m) := finProdFinEquiv (⟨0, hm_pos⟩, ⟨1, by omega⟩)
  have hi₀_val : cellGrid2D m i₀ = !₂[1 / (m : ℝ), 1 / (m : ℝ)] := by simp [cellGrid2D, i₀]
  have hiPos_val : cellGrid2D m iPos = !₂[3 / (m : ℝ), 1 / (m : ℝ)] := by
    simp [cellGrid2D, iPos]; norm_num
  have hiNeg_val : cellGrid2D m iNeg = !₂[1 / (m : ℝ), 3 / (m : ℝ)] := by
    simp [cellGrid2D, iNeg]; norm_num
  have h1_lt_s2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hst_eq : stencil (cellGrid2D m) (c * h) i₀ =
      ({i₀, iPos, iNeg} : Finset (Fin (m * m))).image (cellGrid2D m) := by
    ext y; rw [mem_stencil_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hsq_lt : ‖cellGrid2D m j - cellGrid2D m i₀‖ ^ 2 < (c * h) ^ 2 :=
        pow_lt_pow_left₀ hj (norm_nonneg _) (by norm_num)
      rw [← dist_eq_norm, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hi₀_val] at hsq_lt
      simp only [cellGrid2D, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (2 * ((finProdFinEquiv.symm j).1 : ℝ) + 1) / (m : ℝ) - 1 / (m : ℝ) =
          (2 * ((finProdFinEquiv.symm j).1 : ℝ)) / (m : ℝ) by ring,
        show (2 * ((finProdFinEquiv.symm j).2 : ℝ) + 1) / (m : ℝ) - 1 / (m : ℝ) =
          (2 * ((finProdFinEquiv.symm j).2 : ℝ)) / (m : ℝ) by ring,
        sq_abs, div_pow, mul_pow] at hsq_lt
      have hc2 : c ^ 2 * h ^ 2 = 8 / (m : ℝ) ^ 2 := by
        simp only [c, h, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hc2] at hsq_lt
      have hsumR : ((finProdFinEquiv.symm j).1 : ℝ) ^ 2 +
          ((finProdFinEquiv.symm j).2 : ℝ) ^ 2 < 2 := by
        rw [← add_div, div_lt_div_iff_of_pos_right (by positivity)] at hsq_lt; linarith
      have hsumN : (finProdFinEquiv.symm j).1.1 ^ 2 + (finProdFinEquiv.symm j).2.1 ^ 2 < 2 := by
        exact_mod_cast hsumR
      have ha_lt : (finProdFinEquiv.symm j).1.1 < 2 := by nlinarith
      have hb_lt : (finProdFinEquiv.symm j).2.1 < 2 := by nlinarith
      have hcases : ((finProdFinEquiv.symm j).1.1 = 0 ∧ (finProdFinEquiv.symm j).2.1 = 0) ∨
          ((finProdFinEquiv.symm j).1.1 = 1 ∧ (finProdFinEquiv.symm j).2.1 = 0) ∨
          ((finProdFinEquiv.symm j).1.1 = 0 ∧ (finProdFinEquiv.symm j).2.1 = 1) := by
        by_cases ha0 : (finProdFinEquiv.symm j).1.1 = 0 <;>
          by_cases hb0 : (finProdFinEquiv.symm j).2.1 = 0
        · exact Or.inl ⟨ha0, hb0⟩
        · exact Or.inr (Or.inr ⟨ha0, by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega, hb0⟩)
        · have : 1 ≤ (finProdFinEquiv.symm j).1.1 := by omega
          have : 1 ≤ (finProdFinEquiv.symm j).2.1 := by omega
          nlinarith
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨i₀, by simp, congrArg (cellGrid2D m) ?_⟩
        dsimp only [i₀]; conv_rhs => rw [← finProdFinEquiv.apply_symm_apply j]
        exact congrArg finProdFinEquiv (Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm))
      · refine ⟨iPos, by simp, congrArg (cellGrid2D m) ?_⟩
        dsimp only [iPos]; conv_rhs => rw [← finProdFinEquiv.apply_symm_apply j]
        exact congrArg finProdFinEquiv (Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm))
      · refine ⟨iNeg, by simp, congrArg (cellGrid2D m) ?_⟩
        dsimp only [iNeg]; conv_rhs => rw [← finProdFinEquiv.apply_symm_apply j]
        exact congrArg finProdFinEquiv (Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm))
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rw [← dist_eq_norm]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [dist_self]; dsimp only [c]; positivity
      · have hdist_2m : ∀ k, k = iPos ∨ k = iNeg → dist (cellGrid2D m k) (cellGrid2D m i₀) =
            2 / (m : ℝ) := by
          rintro k (rfl | rfl)
          · have hsq : dist (cellGrid2D m iPos) (cellGrid2D m i₀) ^ 2 = (2 / (m : ℝ)) ^ 2 := by
              rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hiPos_val, hi₀_val]
              simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
                abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
                sq_abs]; ring
            exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
          · have hsq : dist (cellGrid2D m iNeg) (cellGrid2D m i₀) ^ 2 = (2 / (m : ℝ)) ^ 2 := by
              rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, hiNeg_val, hi₀_val]
              simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
                abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
                sq_abs]; ring
            exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hdist_2m iPos (Or.inl rfl)]
          dsimp only [c, h]; rw [mul_div_assoc']; exact div_lt_div_of_pos_right (by linarith) hmR
        · rw [Finset.mem_singleton.mp hj, hdist_2m iNeg (Or.inr rfl)]
          dsimp only [c, h]; rw [mul_div_assoc']; exact div_lt_div_of_pos_right (by linarith) hmR
  have hi₀_pos : 0 < γ (cellGrid2D m i₀) := by
    simp only [γ, hi₀_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 2 * (1 / (m : ℝ)) - 1 / (m : ℝ) = 1 / (m : ℝ) by ring]; positivity
  have hiPos_pos : 0 < γ (cellGrid2D m iPos) := by
    simp only [γ, hiPos_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 2 * (3 / (m : ℝ)) - 1 / (m : ℝ) = 5 / (m : ℝ) by ring]; positivity
  have hiNeg_neg : γ (cellGrid2D m iNeg) < 0 := by
    simp only [γ, hiNeg_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 2 * (1 / (m : ℝ)) - 3 / (m : ℝ) = -(1 / (m : ℝ)) by ring]
    exact neg_lt_zero.mpr (by positivity)
  have hst_card : (stencil (cellGrid2D m) (c * h) i₀).card = 2 + 1 := by
    rw [hst_eq, Finset.card_image_of_injOn hinj.injOn]
    have h01 : i₀ ≠ iPos := finProdFinEquiv.injective.ne (by simp)
    have h02 : i₀ ≠ iNeg := finProdFinEquiv.injective.ne (by simp)
    have h12 : iPos ≠ iNeg := finProdFinEquiv.injective.ne (by simp)
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (3 / 2 : ℝ) - ((m : ℝ) / 2) * z 1
  have hp_mem : p ∈ RadialBasis.euclideanPolySubspace 2 1 := by
    let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    rw [show p = fun z ↦ (3 / 2 : ℝ) + (((-(m : ℝ) / 2) • L1) (z - 0)) from by
      ext z; simp [p, L1]; ring]
    exact affine_add_clm_mem_euclideanPolySubspace 0 (3 / 2 : ℝ) ((-(m : ℝ) / 2) • L1)
  have hp_eq : ∀ y ∈ stencil (cellGrid2D m) (c * h) i₀, fTil y = p y := by
    intro y hy
    rw [hst_eq, Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have hp0 : p (cellGrid2D m i₀) = 1 := by
        simp only [p, hi₀_val, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring
      simp [fTil, hi₀_pos.le, hp0]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · have hp1 : p (cellGrid2D m iPos) = 1 := by
          simp only [p, hiPos_val, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring
        simp [fTil, hiPos_pos.le, hp1]
      · rw [Finset.mem_singleton.mp hj]
        have hp2 : p (cellGrid2D m iNeg) = 0 := by
          simp only [p, hiNeg_val, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring
        simp [fTil, not_le.mpr hiNeg_neg, hp2]
  have hls : IsDiscretePolyLeastSquares 2 1 (stencil (cellGrid2D m) (c * h) i₀) fTil p :=
    ⟨hp_mem, fun q _ ↦ by
      rw [Finset.sum_eq_zero fun y hy ↦ by rw [hp_eq y hy, sub_self, sq_eq_zero_iff]]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  have hind0 : smoothnessIndicator (cellGrid2D m) (c * h) fTil i₀ = 0 := by
    rw [smoothnessIndicator_def, smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hls,
      Finset.sum_eq_zero fun y hy ↦ by rw [hp_eq y hy, sub_self, abs_zero], mul_zero]
  refine ⟨m * m, cellGrid2D m, i₀, iPos, iNeg, hinj, hmem, hγ_ne, ?_, ?_, ?_, ?_, ?_,
    hi₀_pos, hiPos_pos, hiNeg_neg, ?_, ?_⟩
  · rw [hfill]; exact hh_pos
  · rw [hfill]; exact hh_lt
  · rw [hfill, hsep]
    simp only [h]; have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); field_simp
  · rw [hfill, hst_eq]; exact Finset.mem_image_of_mem _ (by simp)
  · rw [hfill, hst_eq]; exact Finset.mem_image_of_mem _ (by simp)
  · rw [hfill]; exact hst_card
  · rw [hfill]; exact hind0

end Papers.arxiv_2412_02286
