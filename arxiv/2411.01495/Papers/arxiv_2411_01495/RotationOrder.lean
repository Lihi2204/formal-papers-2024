module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michał Misiurewicz, Georgios Piliouras, "Interval maps mimicking circle
   rotations", arXiv:2411.01495, https://arxiv.org/abs/2411.01495. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2411_01495.BasinAttraction
public import Papers.arxiv_2411_01495.EosMaps
public import Papers.arxiv_2411_01495.RemarkKernels

/-!
# Circle-Rotation Order Isomorphism and Main Theorem (Theorem 3.3)

This module formalizes the linear and cyclic order isomorphism between the attracting period-$n$
orbit of $F \in \mathfrak{F}$ and the circle rotation by $b = k/n$, together with **Theorem 3.3**
(`\label{thmpern}`, lines 440–442) and its application to EOS maps (`seceos`, lines 554–555)
from Bielawski, Chotibut, Falniowski, Misiurewicz, and Piliouras, *Interval maps mimicking circle
rotations* (`arXiv:2411.01495`).

## Main declarations

- `Papers.arxiv_2411_01495.IsRotationMimickingMap.periodic_orbit_rotation_order`: the
  attracting period-$n$ orbit $(z, F(z), \dots, F^{n-1}(z))$ in $(b - 1, b)$ has the same linear
  order as $(0, G(0), \dots, G^{n-1}(0))$ and the same cyclic order on
  $\mathrm{AddCircle}\,(1 : \mathbb{R})$ as rotation by $b = k/n$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.theorem_3_3_rotation_mimicking_orbit`:
  **Theorem 3.3 (`thmpern`)** combining Lemma 3.1, Lemma 3.2, and the circle-rotation order
  equivalence for a single attracting period-$n$ orbit in $(b - 1, b)$.
- `Papers.arxiv_2411_01495.IsRotationMimickingMap.theorem_3_3_rotation_mimicking_orbit_full`:
  full version of **Theorem 3.3 (`thmpern`)** additionally including immediate-basin membership
  of both critical points $y_+, y_-$ and full-trajectory distance convergence to the orbit for
  Lebesgue almost every $x \in \mathbb{R}$.
- `Papers.arxiv_2411_01495.exists_rotationMimickingMap_witness`: unconditional non-vacuity
  witness showing `IsRotationMimickingMap` is inhabited on the intended parameter domain.
- `Papers.arxiv_2411_01495.exists_eosMap_attracting_periodic_orbit`: application of
  Theorem 3.3 to the EOS family $F_{a, b}(x) = x + b - (e^{-ax} + 1)^{-1}$ for $b = k/n$ and
  all sufficiently large $a$.
- `Papers.arxiv_2411_01495.exists_arctanKernel_attracting_periodic_orbit`: application of
  Theorem 3.3 to the arctangent family of Remark 4.1 for $b = k/n$ and all sufficiently large $a$.
- `Papers.arxiv_2411_01495.exists_erfKernel_attracting_periodic_orbit`: application of
  Theorem 3.3 to the Gaussian / error-function family of Remark 4.1 for $b = k/n$ and all
  sufficiently large $a$.

## Source correspondence

- `rotation-arXiv.tex`, Sections `Section3` and `seceos`:
  - Theorem `thmpern` (lines 440–442):
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.periodic_orbit_rotation_order`,
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.theorem_3_3_rotation_mimicking_orbit`,
    `Papers.arxiv_2411_01495.IsRotationMimickingMap.theorem_3_3_rotation_mimicking_orbit_full`
  - Application to EOS maps (lines 554–555) and Remark 4.1 (lines 567–569):
    `Papers.arxiv_2411_01495.exists_eosMap_attracting_periodic_orbit`,
    `Papers.arxiv_2411_01495.exists_arctanKernel_attracting_periodic_orbit`,
    `Papers.arxiv_2411_01495.exists_erfKernel_attracting_periodic_orbit`

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology Set Dynamics

namespace Papers.arxiv_2411_01495

/-- Cyclic order equivalence on $\mathrm{AddCircle}\,(1 : \mathbb{R})$ (identifying $b - 1$ with
$b$) between the orbit $(z, F(z), \dots, F^{n-1}(z))$ and the circle rotation
$(0, b, 2b, \dots, (n - 1)b) \bmod 1$. -/
@[expose] noncomputable def HasCircleRotationCyclicOrder
    (b : ℝ) (n : ℕ) (F : ℝ → ℝ) (z : ℝ) : Prop :=
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  ∀ i < n, ∀ j < n,
    ((AddCircle.equivIco (1 : ℝ) (b - 1) ((F^[i] z : ℝ) : AddCircle (1 : ℝ)) : ℝ) <
        (AddCircle.equivIco (1 : ℝ) (b - 1) ((F^[j] z : ℝ) : AddCircle (1 : ℝ)) : ℝ)) ↔
      ((AddCircle.equivIco (1 : ℝ) (b - 1) (i • (b : AddCircle (1 : ℝ))) : ℝ) <
        (AddCircle.equivIco (1 : ℝ) (b - 1) (j • (b : AddCircle (1 : ℝ))) : ℝ))

/-- Defining formula for `HasCircleRotationCyclicOrder`. -/
theorem hasCircleRotationCyclicOrder_def (b : ℝ) (n : ℕ) (F : ℝ → ℝ) (z : ℝ) :
    HasCircleRotationCyclicOrder b n F z =
      (have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      ∀ i < n, ∀ j < n,
        ((AddCircle.equivIco (1 : ℝ) (b - 1) ((F^[i] z : ℝ) : AddCircle (1 : ℝ)) : ℝ) <
            (AddCircle.equivIco (1 : ℝ) (b - 1) ((F^[j] z : ℝ) : AddCircle (1 : ℝ)) : ℝ)) ↔
          ((AddCircle.equivIco (1 : ℝ) (b - 1) (i • (b : AddCircle (1 : ℝ))) : ℝ) <
            (AddCircle.equivIco (1 : ℝ) (b - 1) (j • (b : AddCircle (1 : ℝ))) : ℝ))) := rfl

/-- Pointwise characterization of `HasCircleRotationCyclicOrder`. -/
@[simp]
theorem hasCircleRotationCyclicOrder_iff (b : ℝ) (n : ℕ) (F : ℝ → ℝ) (z : ℝ) :
    HasCircleRotationCyclicOrder b n F z ↔
      (have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      ∀ i < n, ∀ j < n,
        ((AddCircle.equivIco (1 : ℝ) (b - 1) ((F^[i] z : ℝ) : AddCircle (1 : ℝ)) : ℝ) <
            (AddCircle.equivIco (1 : ℝ) (b - 1) ((F^[j] z : ℝ) : AddCircle (1 : ℝ)) : ℝ)) ↔
          ((AddCircle.equivIco (1 : ℝ) (b - 1) (i • (b : AddCircle (1 : ℝ))) : ℝ) <
            (AddCircle.equivIco (1 : ℝ) (b - 1) (j • (b : AddCircle (1 : ℝ))) : ℝ))) :=
  Iff.rfl

private lemma tendsto_infDist_orbit_of_subseq {f : ℝ → ℝ} (hf : Continuous f)
    {n : ℕ} (hn_pos : 0 < n) {z x : ℝ} (hz_fix : f^[n] z = z)
    (hsub : ∃ j < n, Tendsto (fun q : ℕ ↦ f^[q * n] x) atTop (𝓝 (f^[j] z))) :
    Tendsto (fun m : ℕ ↦ Metric.infDist (f^[m] x) ((fun i ↦ f^[i] z) '' Set.Iio n))
      atTop (𝓝 0) := by
  rcases hsub with ⟨j, _, hj_tend⟩
  let O : Set ℝ := (fun i ↦ f^[i] z) '' Set.Iio n
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbranch : ∀ r : Fin n,
      ∃ Qr : ℕ, ∀ q ≥ Qr, dist (f^[q * n + r.1] x) (f^[(r.1 + j) % n] z) < ε := by
    intro r
    have hcont : ContinuousAt (f^[r.1]) (f^[j] z) := (hf.iterate r.1).continuousAt
    have horb : f^[r.1] (f^[j] z) = f^[(r.1 + j) % n] z := by
      rw [← Function.iterate_add_apply]
      conv_lhs =>
        rw [← Nat.mod_add_div (r.1 + j) n, Function.iterate_add_apply,
          Function.iterate_mul, Function.iterate_fixed hz_fix]
    have htend : Tendsto (fun q : ℕ ↦ f^[q * n + r.1] x) atTop (𝓝 (f^[(r.1 + j) % n] z)) := by
      rw [← horb]
      refine (hcont.tendsto.comp hj_tend).congr fun q ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Function.iterate_add_apply, add_comm]
    exact (Metric.tendsto_atTop.mp htend) ε hε
  choose Q hQ using hbranch
  let N₀ : ℕ := Finset.univ.sup Q
  refine ⟨N₀ * n, fun m hm ↦ ?_⟩
  let q : ℕ := m / n
  let r : Fin n := ⟨m % n, Nat.mod_lt m hn_pos⟩
  have hq_ge : Q r ≤ q :=
    le_trans (Finset.le_sup (Finset.mem_univ r)) ((Nat.le_div_iff_mul_le hn_pos).mpr hm)
  have hm_eq : q * n + r.1 = m := Nat.div_add_mod' m n
  have hdist : dist (f^[m] x) (f^[(r.1 + j) % n] z) < ε := hm_eq ▸ hQ r q hq_ge
  have hmem_O : f^[(r.1 + j) % n] z ∈ O := Set.mem_image_of_mem _ (Nat.mod_lt _ hn_pos)
  have hinf_le : Metric.infDist (f^[m] x) O ≤ dist (f^[m] x) (f^[(r.1 + j) % n] z) :=
    Metric.infDist_le_dist_of_mem hmem_O
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact lt_of_le_of_lt hinf_le hdist

namespace IsRotationMimickingMap

variable {k n : ℕ} {g : ℝ → ℝ} {yMinus yPlus ε : ℝ}

/-- Helper deriving the linear and cyclic circle-rotation order equivalence from any periodic
orbit witness $(v, z)$ produced by Lemma 3.1. -/
private theorem rotation_order_of_periodic_witness
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) {v z : ℝ}
    (hyp_lt : yPlus < 1 / (2 * (n : ℝ))) (hv_gt : 1 / (2 * (n : ℝ)) < v)
    (hz_Ioo : z ∈ Set.Ioo yPlus v)
    (hlap_props : ∀ r ≤ n - 1,
      StrictMonoOn ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r]) (Set.Icc yPlus v) ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] '' Set.Icc yPlus v =
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ∧
      (rotationCellIndex k n r < 0 →
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ⊆ Set.Iic yMinus) ∧
      (0 ≤ rotationCellIndex k n r →
        Set.Icc ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] yPlus)
          ((intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v) ⊆ Set.Ici yPlus) ∧
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[r] v -
        (rotationCellIndex k n r : ℝ) / (n : ℝ) < 3 / (2 * (n : ℝ)))
    (hz_fix : (intervalMap ((k : ℝ) / (n : ℝ)) g)^[n] z = z)
    (hz_orbit_bounds : ∀ j < n,
      (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z ∈
        Set.Ioo ((k : ℝ) / (n : ℝ) - 1) ((k : ℝ) / (n : ℝ)) ∧
      (rotationCellIndex k n j < 0 →
        (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z < yMinus) ∧
      (0 ≤ rotationCellIndex k n j →
        yPlus < (intervalMap ((k : ℝ) / (n : ℝ)) g)^[j] z)) :
    let b := (k : ℝ) / (n : ℝ)
    let F := intervalMap b g
    let G := idealPiecewiseRotation b
    (∀ i < n, ∀ j < n, F^[i] z < F^[j] z ↔ G^[i] 0 < G^[j] 0) ∧
      (∀ i < n, ∀ j < n,
        ((F^[i] z : ℝ) : AddCircle (1 : ℝ)) = ((F^[j] z : ℝ) : AddCircle (1 : ℝ)) ↔ i = j) ∧
      HasCircleRotationCyclicOrder b n F z := by
  intro b F G
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := h.n_pos
  obtain ⟨jStar, ⟨hj1, hj2, hcj⟩, _⟩ :=
    exists_unique_rotationCellIndex_eq_neg_one h.k_pos h.k_lt_n h.coprime_kn
  have hz_drift := h.periodic_orbit_cell_drift hj1 hj2 hcj hyp_lt hv_gt (Ioo_subset_Icc_self hz_Ioo)
    hz_fix hlap_props hz_orbit_bounds
  have hcell_lt_imp : ∀ i < n, ∀ j < n,
      rotationCellIndex k n i < rotationCellIndex k n j → F^[i] z < F^[j] z := by
    intro i hi j hj hcij
    have hdi := (abs_lt.mp (hz_drift i (by omega))).2
    have hdj := (abs_lt.mp (hz_drift j (by omega))).1
    have h1n_le : 1 / (n : ℝ) ≤
        (rotationCellIndex k n j : ℝ) / (n : ℝ) - (rotationCellIndex k n i : ℝ) / (n : ℝ) := by
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have : (1 : ℝ) ≤ ((rotationCellIndex k n j - rotationCellIndex k n i : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ rotationCellIndex k n j - rotationCellIndex k n i)
      rwa [Int.cast_sub] at this
    have hhalf2 : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by field_simp; ring
    linarith
  have hcomb_order : ∀ i < n, ∀ j < n, F^[i] z < F^[j] z ↔ G^[i] 0 < G^[j] 0 := by
    intro i hi j hj
    have hci : G^[i] 0 = (rotationCellIndex k n i : ℝ) / (n : ℝ) :=
      idealPiecewiseRotation_iterate_zero h.k_pos h.k_lt_n i
    have hcj' : G^[j] 0 = (rotationCellIndex k n j : ℝ) / (n : ℝ) :=
      idealPiecewiseRotation_iterate_zero h.k_pos h.k_lt_n j
    rw [hci, hcj', div_lt_div_iff_of_pos_right hn_pos, Int.cast_lt]
    constructor
    · intro hlt
      rcases lt_trichotomy (rotationCellIndex k n i) (rotationCellIndex k n j) with h1 | h2 | h3
      · exact h1
      · exfalso
        by_cases hij : i = j
        · subst hij; exact lt_irrefl _ hlt
        · have h0_mem : (0 : ℝ) ∈ Set.Ico (b - 1) b := by
            have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr h.k_pos) hn_pos
            have hb_lt1 : b < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr h.k_lt_n)
            exact ⟨by linarith, hb_pos⟩
          have ha_mem : G^[min i j] 0 ∈ Set.Ico (b - 1) b :=
            ((idealPiecewiseRotation_iterate_period_n h.k_pos h.k_lt_n h.coprime_kn).1.iterate
              (min i j)) h0_mem
          have hsep := one_div_n_le_abs_idealPiecewiseRotation_iterate_sub
            h.k_pos h.k_lt_n h.coprime_kn ha_mem
            (by omega : 1 ≤ max i j - min i j) (by omega : max i j - min i j ≤ n - 1)
          have hshift_eq : G^[max i j - min i j] (G^[min i j] 0) = G^[max i j] 0 := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (min_le_max)]
          have hGi_eq_Gj : G^[i] 0 = G^[j] 0 := by rw [hci, hcj', h2]
          have hmax_min : G^[max i j] 0 = G^[min i j] 0 := by
            rcases le_total i j with hle | hle
            · rw [max_eq_right hle, min_eq_left hle, hGi_eq_Gj]
            · rw [max_eq_left hle, min_eq_right hle, hGi_eq_Gj]
          rw [hshift_eq, hmax_min, sub_self, abs_zero] at hsep
          have hpos1n : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
          linarith
      · exact absurd (hcell_lt_imp j hj i hi h3) (lt_asymm hlt)
    · exact hcell_lt_imp i hi j hj
  have hcoe_G : ∀ r : ℕ,
      ((G^[r] 0 : ℝ) : AddCircle (1 : ℝ)) = r • (b : AddCircle (1 : ℝ)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', succ_nsmul, ← ih]
      dsimp [G]
      by_cases hneg : G^[r] 0 < 0
      · rw [idealPiecewiseRotation_of_neg hneg, AddCircle.coe_add]
      · rw [idealPiecewiseRotation_of_nonneg (not_lt.mp hneg), sub_eq_add_neg,
          AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_period,
          neg_zero, add_zero]
  have hG_mem_Ico : ∀ r : ℕ, G^[r] 0 ∈ Set.Ico (b - 1) (b - 1 + 1) := by
    intro r
    rw [show b - 1 + 1 = b by ring]
    dsimp [G]
    rw [idealPiecewiseRotation_iterate_zero h.k_pos h.k_lt_n r]
    obtain ⟨hc_lo, hc_hi⟩ := rotationCellIndex_bounds h.k_pos h.k_lt_n r
    refine ⟨?_, ?_⟩
    · have : ((k : ℤ) - (n : ℤ) : ℝ) ≤ (rotationCellIndex k n r : ℝ) := by exact_mod_cast hc_lo
      have hdiv : ((k : ℤ) - (n : ℤ) : ℝ) / (n : ℝ) = b - 1 := by
        dsimp [b]; push_cast; field_simp
      rw [← hdiv]
      exact div_le_div_of_nonneg_right this hn_pos.le
    · have : (rotationCellIndex k n r : ℝ) < (k : ℝ) := by
        exact_mod_cast (by omega : rotationCellIndex k n r < (k : ℤ))
      exact (div_lt_div_iff_of_pos_right hn_pos).mpr this
  have hFz_mem_Ico : ∀ r < n, F^[r] z ∈ Set.Ico (b - 1) (b - 1 + 1) := fun r hr ↦ by
    rw [show b - 1 + 1 = b by ring]
    exact Ioo_subset_Ico_self (hz_orbit_bounds r hr).1
  refine ⟨hcomb_order, ?_, ?_⟩
  · intro i hi j hj
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (hFz_mem_Ico i hi) (hFz_mem_Ico j hj)]
    refine ⟨fun heq ↦ ?_, fun h_eq ↦ h_eq ▸ rfl⟩
    by_contra hne
    have hlt_or : G^[i] 0 < G^[j] 0 ∨ G^[j] 0 < G^[i] 0 := by
      dsimp [G]
      rw [idealPiecewiseRotation_iterate_zero h.k_pos h.k_lt_n i,
        idealPiecewiseRotation_iterate_zero h.k_pos h.k_lt_n j,
        div_lt_div_iff_of_pos_right hn_pos, Int.cast_lt,
        div_lt_div_iff_of_pos_right hn_pos, Int.cast_lt]
      have hc_ne : rotationCellIndex k n i ≠ rotationCellIndex k n j := fun hc_eq ↦
        hne (rotationCellIndex_injOn h.coprime_kn hi hj hc_eq)
      omega
    rcases hlt_or with hGl | hGl
    · exact absurd ((hcomb_order i hi j hj).mpr hGl) (by linarith)
    · exact absurd ((hcomb_order j hj i hi).mpr hGl) (by linarith)
  · intro i hi j hj
    rw [← hcoe_G i, ← hcoe_G j,
      AddCircle.equivIco_coe_of_mem (hFz_mem_Ico i hi),
      AddCircle.equivIco_coe_of_mem (hFz_mem_Ico j hj),
      AddCircle.equivIco_coe_of_mem (hG_mem_Ico i),
      AddCircle.equivIco_coe_of_mem (hG_mem_Ico j)]
    exact hcomb_order i hi j hj

/-- **Theorem 3.3 (`thmpern`, order properties)**: the attracting period-$n$ orbit
$(z, F(z), \dots, F^{n-1}(z))$ in $(b - 1, b)$ has the exact same linear order as the orbit
$(0, G(0), \dots, G^{n-1}(0))$ of the piecewise translation $G$, and under the quotient map
$\mathbb{R} \to \mathrm{AddCircle}\,(1 : \mathbb{R})$ gluing $b - 1$ with $b$, its cyclic order
coincides with the circle rotation by $b = k/n$. -/
theorem periodic_orbit_rotation_order
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let b := (k : ℝ) / (n : ℝ)
    let F := intervalMap b g
    let G := idealPiecewiseRotation b
    ∃ z ∈ Set.Ioo (b - 1) b,
      F^[n] z = z ∧
      (∀ i < n, ∀ j < n, F^[i] z < F^[j] z ↔ G^[i] 0 < G^[j] 0) ∧
      (∀ i < n, ∀ j < n,
        ((F^[i] z : ℝ) : AddCircle (1 : ℝ)) = ((F^[j] z : ℝ) : AddCircle (1 : ℝ)) ↔ i = j) ∧
      HasCircleRotationCyclicOrder b n F z := by
  intro b F G
  have hn_ge1 : 1 ≤ n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨_, z, hyp_lt, hv_gt, hz_Ioo, hlap_props, _, _, hz_fix, _, _, _, _,
    hz_orbit_bounds, _, _, _⟩ := h.lemma_3_1_attracting_periodic_orbit
  obtain ⟨hord, hinj, hcirc⟩ := h.rotation_order_of_periodic_witness hyp_lt hv_gt hz_Ioo hlap_props
    hz_fix hz_orbit_bounds
  exact ⟨z, (hz_orbit_bounds 0 hn_ge1).1, hz_fix, hord, hinj, hcirc⟩

/-- **Theorem 3.3 (`thmpern`)**: for $b = k/n$ with $0 < k < n$ coprime and every
$F \in \mathfrak{F}$, there exists an attracting periodic orbit of $F$ of minimal period $n$
that attracts trajectories of Lebesgue almost all points of $\mathbb{R}$, lies in the first and
third laps inside the invariant interval $[b - 1, b]$, and has the same cyclic order on
$\mathrm{AddCircle}\,(1 : \mathbb{R})$ as rotation by $b$. -/
theorem theorem_3_3_rotation_mimicking_orbit
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let b := (k : ℝ) / (n : ℝ)
    let F := intervalMap b g
    let G := idealPiecewiseRotation b
    ∃ z ∈ Set.Ioo (b - 1) b,
      F^[n] z = z ∧
      0 < deriv (F^[n]) z ∧
      deriv (F^[n]) z < 1 ∧
      (∀ i : ℕ, 1 ≤ i → i < n → F^[i] z ≠ z) ∧
      (∀ j < n,
        F^[j] z ∈ Set.Ioo (b - 1) b ∧
        (rotationCellIndex k n j < 0 → F^[j] z < yMinus) ∧
        (0 ≤ rotationCellIndex k n j → yPlus < F^[j] z)) ∧
      volume {x : ℝ | ¬ ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))} = 0 ∧
      (∀ i < n, ∀ j < n, F^[i] z < F^[j] z ↔ G^[i] 0 < G^[j] 0) ∧
      HasCircleRotationCyclicOrder b n F z := by
  intro b F G
  have hn_ge1 : 1 ≤ n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨_, z, hyp_lt, hv_gt, hz_Ioo, hlap_props, _, hFn_dIcc, hz_fix, _, hz_dpos, hz_dlt1,
    hz_min_per, hz_orbit_bounds, hconv_images, hyPlus_basin, hyMinus_basin⟩ :=
    h.lemma_3_1_attracting_periodic_orbit
  obtain ⟨hvol, _⟩ := h.ae_attracted_of_periodic_witness hyp_lt hv_gt hz_Ioo hlap_props
    hFn_dIcc hz_fix hconv_images hyPlus_basin hyMinus_basin
  obtain ⟨hord, _, hcirc⟩ := h.rotation_order_of_periodic_witness hyp_lt hv_gt hz_Ioo hlap_props
    hz_fix hz_orbit_bounds
  exact ⟨z, (hz_orbit_bounds 0 hn_ge1).1, hz_fix, hz_dpos, hz_dlt1, hz_min_per, hz_orbit_bounds,
    hvol, hord, hcirc⟩

/-- **Theorem 3.3 (`thmpern`, full version with immediate-basin critical points and full-orbit
convergence)**: combines Lemma 3.1 (including immediate-basin membership of both critical points
$y_+, y_-$), Lemma 3.2 (both subsequence and full-trajectory Hausdorff/infDist convergence for
Lebesgue almost every $x \in \mathbb{R}$), and linear/cyclic circle-rotation order equivalence. -/
theorem theorem_3_3_rotation_mimicking_orbit_full
    (h : IsRotationMimickingMap k n g yMinus yPlus ε) :
    let b := (k : ℝ) / (n : ℝ)
    let F := intervalMap b g; let G := idealPiecewiseRotation b
    ∃ z ∈ Set.Ioo (b - 1) b,
      F^[n] z = z ∧
      0 < deriv (F^[n]) z ∧
      deriv (F^[n]) z < 1 ∧
      (∀ i : ℕ, 1 ≤ i → i < n → F^[i] z ≠ z) ∧
      (∀ j < n,
        F^[j] z ∈ Set.Ioo (b - 1) b ∧
        (rotationCellIndex k n j < 0 → F^[j] z < yMinus) ∧
        (0 ≤ rotationCellIndex k n j → yPlus < F^[j] z)) ∧
      (let basin : Set ℝ :=
        {x : ℝ | ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))}
      yPlus ∈ connectedComponentIn basin z ∧
      ∃ j < n, yMinus ∈ connectedComponentIn basin (F^[j] z)) ∧
      volume {x : ℝ | ¬ ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))} = 0 ∧
      volume {x : ℝ | ¬ Tendsto (fun m : ℕ ↦
        Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)) atTop (𝓝 0)} = 0 ∧
      (∀ i < n, ∀ j < n, F^[i] z < F^[j] z ↔ G^[i] 0 < G^[j] 0) ∧
      HasCircleRotationCyclicOrder b n F z := by
  intro b F G
  have hn_pos : 0 < n := lt_trans h.k_pos h.k_lt_n
  obtain ⟨v, z, hyp_lt, hv_gt, hz_Ioo, hlap_props, _, hFn_dIcc, hz_fix, _, hz_dpos, hz_dlt1,
    hz_min_per, hz_orbit_bounds, hconv_images, hyPlus_basin, hyMinus_basin⟩ :=
    h.lemma_3_1_attracting_periodic_orbit
  obtain ⟨hvol, hae⟩ := h.ae_attracted_of_periodic_witness hyp_lt hv_gt hz_Ioo hlap_props
    hFn_dIcc hz_fix hconv_images hyPlus_basin hyMinus_basin
  obtain ⟨hord, _, hcirc⟩ := h.rotation_order_of_periodic_witness hyp_lt hv_gt hz_Ioo hlap_props
    hz_fix hz_orbit_bounds
  have hyp_lt_v : yPlus < v := hyp_lt.trans hv_gt
  let basin : Set ℝ :=
    {x : ℝ | ∃ j < n, Tendsto (fun m : ℕ ↦ F^[m * n] x) atTop (𝓝 (F^[j] z))}
  have hIcc_sub_comp : ∀ j < n,
      Set.Icc (F^[j] yPlus) (F^[j] v) ⊆ connectedComponentIn basin (F^[j] z) := by
    intro j hj
    have hmono := (hlap_props j (by omega)).1
    have hzj_mem : F^[j] z ∈ Set.Icc (F^[j] yPlus) (F^[j] v) :=
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hyp_lt_v.le) (Ioo_subset_Icc_self hz_Ioo)
        hz_Ioo.1.le,
       hmono.monotoneOn (Ioo_subset_Icc_self hz_Ioo) (right_mem_Icc.mpr hyp_lt_v.le)
        hz_Ioo.2.le⟩
    have hsub_basin : Set.Icc (F^[j] yPlus) (F^[j] v) ⊆ basin :=
      fun w hw ↦ ⟨j, hj, hconv_images j hj w hw⟩
    exact isPreconnected_Icc.subset_connectedComponentIn hzj_mem hsub_basin
  have hyp_in_comp : yPlus ∈ connectedComponentIn basin z := by
    have h0 := hIcc_sub_comp 0 hn_pos
    simp only [Function.iterate_zero_apply] at h0
    exact h0 (left_mem_Icc.mpr hyp_lt_v.le)
  have hym_in_comp : ∃ j < n, yMinus ∈ connectedComponentIn basin (F^[j] z) := by
    rcases Set.mem_iUnion.mp hyMinus_basin with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hj_lt, hy_mem⟩
    exact ⟨j, hj_lt, hIcc_sub_comp j hj_lt hy_mem⟩
  have hae_full : ∀ᵐ x ∂volume, Tendsto (fun m : ℕ ↦
      Metric.infDist (F^[m] x) ((fun j ↦ F^[j] z) '' Set.Iio n)) atTop (𝓝 0) :=
    hae.mono fun x hx ↦ tendsto_infDist_orbit_of_subseq h.continuous_F hn_pos hz_fix hx
  exact ⟨z, (hz_orbit_bounds 0 hn_pos).1, hz_fix, hz_dpos, hz_dlt1, hz_min_per, hz_orbit_bounds,
    ⟨hyp_in_comp, hym_in_comp⟩, hvol, ae_iff.mp hae_full, hord, hcirc⟩

end IsRotationMimickingMap

/-- Unconditional non-vacuity witness: the class $\mathfrak{F}$ (`IsRotationMimickingMap`) is
inhabited on the intended parameter domain (instantiated at $b = 3/11$ as in Figure 1). -/
theorem exists_rotationMimickingMap_witness :
    ∃ (k n : ℕ) (g : ℝ → ℝ) (yMinus yPlus ε : ℝ),
      IsRotationMimickingMap k n g yMinus yPlus ε := by
  obtain ⟨a₀, _, ha⟩ := exists_eosMap_isRotationMimickingMap (k := 3) (n := 11)
    (by norm_num) (by norm_num) (by decide)
  obtain ⟨ε, _, hF⟩ := ha a₀ le_rfl
  exact ⟨3, 11, eosKernel a₀, eosCritMinus a₀, eosCritPlus a₀, ε, hF⟩

/-- **Section 4 + Theorem 3.3**: for $b = k/n$ ($0 < k < n$ coprime) and every sufficiently large
$a$, the EOS map $F_{a, b}(x) = x + b - (e^{-ax} + 1)^{-1}$ possesses an attracting period-$n$
orbit in $(b - 1, b)$ lying in the first and third laps that attracts trajectories of Lebesgue
almost all points of $\mathbb{R}$ and has the cyclic order of circle rotation by $b$. -/
theorem exists_eosMap_attracting_periodic_orbit {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    let b := (k : ℝ) / (n : ℝ)
    let G := idealPiecewiseRotation b
    ∃ a₀ : ℝ, 4 < a₀ ∧ ∀ a ≥ a₀,
      ∃ z ∈ Set.Ioo (b - 1) b,
        (eosMap a b)^[n] z = z ∧
        0 < deriv ((eosMap a b)^[n]) z ∧
        deriv ((eosMap a b)^[n]) z < 1 ∧
        (∀ i : ℕ, 1 ≤ i → i < n → (eosMap a b)^[i] z ≠ z) ∧
        (∀ j < n,
          (eosMap a b)^[j] z ∈ Set.Ioo (b - 1) b ∧
          (rotationCellIndex k n j < 0 → (eosMap a b)^[j] z < eosCritMinus a) ∧
          (0 ≤ rotationCellIndex k n j → eosCritPlus a < (eosMap a b)^[j] z)) ∧
        volume {x : ℝ | ¬ ∃ j < n,
          Tendsto (fun m : ℕ ↦ (eosMap a b)^[m * n] x) atTop (𝓝 ((eosMap a b)^[j] z))} = 0 ∧
        (∀ i < n, ∀ j < n, (eosMap a b)^[i] z < (eosMap a b)^[j] z ↔ G^[i] 0 < G^[j] 0) ∧
        HasCircleRotationCyclicOrder b n (eosMap a b) z := by
  intro b G
  obtain ⟨a₀, ha₀, hfam⟩ := exists_eosMap_isRotationMimickingMap hk hkn hcop
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨ε, _, hF⟩ := hfam a ha
  simpa only [eosMap_def] using hF.theorem_3_3_rotation_mimicking_orbit

/-- **Remark 4.1 + Theorem 3.3**: for $b = k/n$ ($0 < k < n$ coprime) and every sufficiently large
$a$, the interval map $F(x) = x + b - (\frac{1}{2} + \frac{1}{\pi}\arctan(ax))$ satisfies the
conclusions of Theorem 3.3. -/
theorem exists_arctanKernel_attracting_periodic_orbit {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    let b := (k : ℝ) / (n : ℝ)
    let G := idealPiecewiseRotation b
    ∃ a₀ : ℝ, Real.pi < a₀ ∧ ∀ a ≥ a₀,
      let Fa := intervalMap b (arctanKernel a)
      ∃ z ∈ Set.Ioo (b - 1) b,
        Fa^[n] z = z ∧
        0 < deriv (Fa^[n]) z ∧
        deriv (Fa^[n]) z < 1 ∧
        (∀ i : ℕ, 1 ≤ i → i < n → Fa^[i] z ≠ z) ∧
        (∀ j < n,
          Fa^[j] z ∈ Set.Ioo (b - 1) b ∧
          (rotationCellIndex k n j < 0 → Fa^[j] z < arctanCritMinus a) ∧
          (0 ≤ rotationCellIndex k n j → arctanCritPlus a < Fa^[j] z)) ∧
        volume {x : ℝ |
          ¬ ∃ j < n, Tendsto (fun m : ℕ ↦ Fa^[m * n] x) atTop (𝓝 (Fa^[j] z))} = 0 ∧
        (∀ i < n, ∀ j < n, Fa^[i] z < Fa^[j] z ↔ G^[i] 0 < G^[j] 0) ∧
        HasCircleRotationCyclicOrder b n Fa z := by
  intro b G
  obtain ⟨a₀, ha₀, hfam⟩ := exists_arctanKernel_isRotationMimickingMap hk hkn hcop
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨ε, _, hF⟩ := hfam a ha
  exact hF.theorem_3_3_rotation_mimicking_orbit

/-- **Remark 4.1 + Theorem 3.3**: for $b = k/n$ ($0 < k < n$ coprime) and every sufficiently large
$a$, the interval map $F(x) = x + b - (\frac{1}{2} + \frac{1}{\sqrt{\pi}} \int_0^{ax}
e^{-t^2}\,dt)$ satisfies the conclusions of Theorem 3.3. -/
theorem exists_erfKernel_attracting_periodic_orbit {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    let b := (k : ℝ) / (n : ℝ)
    let G := idealPiecewiseRotation b
    ∃ a₀ : ℝ, Real.sqrt Real.pi < a₀ ∧ ∀ a ≥ a₀,
      let Fa := intervalMap b (erfKernel a)
      ∃ z ∈ Set.Ioo (b - 1) b,
        Fa^[n] z = z ∧
        0 < deriv (Fa^[n]) z ∧
        deriv (Fa^[n]) z < 1 ∧
        (∀ i : ℕ, 1 ≤ i → i < n → Fa^[i] z ≠ z) ∧
        (∀ j < n,
          Fa^[j] z ∈ Set.Ioo (b - 1) b ∧
          (rotationCellIndex k n j < 0 → Fa^[j] z < erfCritMinus a) ∧
          (0 ≤ rotationCellIndex k n j → erfCritPlus a < Fa^[j] z)) ∧
        volume {x : ℝ |
          ¬ ∃ j < n, Tendsto (fun m : ℕ ↦ Fa^[m * n] x) atTop (𝓝 (Fa^[j] z))} = 0 ∧
        (∀ i < n, ∀ j < n, Fa^[i] z < Fa^[j] z ↔ G^[i] 0 < G^[j] 0) ∧
        HasCircleRotationCyclicOrder b n Fa z := by
  intro b G
  obtain ⟨a₀, ha₀, hfam⟩ := exists_erfKernel_isRotationMimickingMap hk hkn hcop
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨ε, _, hF⟩ := hfam a ha
  exact hF.theorem_3_3_rotation_mimicking_orbit

end Papers.arxiv_2411_01495

