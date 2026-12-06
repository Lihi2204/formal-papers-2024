module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarBiLipschitz.DiskToSquare
public import PaperLib.Topology.MetricSpace.SeparatedSet

import PaperLib.Analysis.PlanarBiLipschitz.LineSeparation
import Papers.arxiv_2410_22294.SeparationDetour

/-!
# Separation of Discrete Planar Sets by a Bi-Lipschitz Curve (`arXiv:2410.22294`)

This module completes Section 4 of Dymond and Kaluža (`arXiv:2410.22294`,
`2d_p.tex`) under standard Lean axioms. Combining the periodic
square-wave curve `sepPhi`, shifted lattice squares `sepSquare`, and combined detour curve
`sepGamma` with preconnectedness of punctured vertical square-wave teeth
(`isPreconnected_toothDown`) and planar separation by bi-Lipschitz lines, we prove
`exists_separating_bilipschitz_curve`: every `s`-separated subset `X ⊆ ℝ × [s, w - s]`
(`0 < s < 1 ≤ w`) and arbitrary subset `Y ⊆ X` admit a `(1200 * w / s)`-bi-Lipschitz curve
`γ : ℝ → ℝ²` inside `ℝ × [0, w]` at distance at least `2 * s / 100` from `X` whose complementary
components `W_minus` (containing `ℝ × (-∞, 0)`) and `W_plus` (containing `ℝ × (w, ∞)`) satisfy
`Y ⊆ W_minus` and `X \ Y ⊆ W_plus`.

## Main declarations

- `Papers.arxiv_2410_22294.isPreconnected_toothDown`: preconnectedness of the union of the open
  lower half-plane `ℝ × (-∞, 0)` with a punctured vertical tooth
  `((16 * n * r, (16 * n + 8) * r) × (-∞, w)) \ ⋃_{q ∈ S} cl B_∞(q, 4 * r)`.
- `Papers.arxiv_2410_22294.exists_separating_bilipschitz_curve`: existence of a globally
  symmetrically `(1200 * w / s)`-bi-Lipschitz curve separating `Y` and `X \ Y` inside the strip
  `ℝ × [0, w]`.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Theorem 1.7 (`2d_p.tex:328-335`),
  Section 4, Eq. (28) (`2d_p.tex:832-834`).

## Formalization Notes

None.
-/

public section

open EuclideanSpace Function Metric Set Topology

namespace Papers.arxiv_2410_22294

/-! ### Local Planar Norm, Segment, and Half-Space Helpers -/

private lemma norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ :=
  (abs_apply_le_supNorm x i).trans (supNorm_le_norm x)

private lemma norm_vec2_zero_right (a : ℝ) :
    ‖(!₂[a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = |a| :=
  sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp (by rw [norm_sq_eq]; simp [sq_abs])

private lemma vec2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

private lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma coord_mem_segment {u v z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ segment ℝ u v)
    (i : Fin 2) : min (u i) (v i) ≤ z i ∧ z i ≤ max (u i) (v i) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hval : (a • u + b • v) i = a * u i + b * v i := rfl
  rw [hval]
  refine ⟨?_, ?_⟩
  · calc min (u i) (v i) = (a + b) * min (u i) (v i) := by rw [hab, one_mul]
      _ = a * min (u i) (v i) + b * min (u i) (v i) := add_mul a b _
      _ ≤ a * u i + b * v i := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  · calc a * u i + b * v i ≤ a * max (u i) (v i) + b * max (u i) (v i) := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max (u i) (v i) := (add_mul a b _).symm
      _ = max (u i) (v i) := by rw [hab, one_mul]

private lemma isPreconnected_halfSpace_lt (c : ℝ) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | z 1 < c} := by
  refine Convex.isPreconnected (fun x hx y hy a b ha hb hab ↦ ?_)
  simp only [mem_ofPred_eq] at hx hy ⊢
  have hval : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  rw [hval]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simp [hy]
  · calc a * x 1 + b * y 1 < a * c + b * c :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)
      _ = (a + b) * c := (add_mul a b c).symm
      _ = c := by rw [hab, one_mul]

private lemma isPreconnected_halfSpace_gt (c : ℝ) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | c < z 1} := by
  refine Convex.isPreconnected (fun x hx y hy a b ha hb hab ↦ ?_)
  simp only [mem_ofPred_eq] at hx hy ⊢
  have hval : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  rw [hval]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simp [hy]
  · calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ < a * x 1 + b * y 1 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)

/-! ### Punctured Tooth Preconnectedness and Bi-Lipschitz Curve Separation -/

/-- For `r > 0`, `w > 0`, `n : ℤ`, and any `88 * r`-separated set `S ⊆ (rℤ \ 4rℤ) × ℝ`, the union
of the open lower half-plane `{z | z 1 < 0}` with the punctured vertical tooth
`{z | 16 * n * r < z 0 < (16 * n + 8) * r ∧ z 1 < w} \ ⋃_{q ∈ S} {z | supNorm (z - q) ≤ 4 * r}` is
preconnected. -/
theorem isPreconnected_toothDown {r w : ℝ} (hr : 0 < r) (n : ℤ)
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_lat : ∀ q ∈ S, ∃ k₁ : ℤ, ¬ 4 ∣ k₁ ∧ q 0 = (k₁ : ℝ) * r)
    (hS_sep : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ → 88 * r ≤ dist q₁ q₂) :
    IsPreconnected ({z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} ∪
      ({z : EuclideanSpace ℝ (Fin 2) |
          16 * (n : ℝ) * r < z 0 ∧ z 0 < (16 * (n : ℝ) + 8) * r ∧ z 1 < w} \
        ⋃ q ∈ S, {z | supNorm (z - q) ≤ 4 * r})) := by
  set T := {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} ∪
    ({z : EuclideanSpace ℝ (Fin 2) |
        16 * (n : ℝ) * r < z 0 ∧ z 0 < (16 * (n : ℝ) + 8) * r ∧ z 1 < w} \
      ⋃ q ∈ S, {z | supNorm (z - q) ≤ 4 * r})
  set A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ {z ∈ T | z 1 < (m : ℝ) * (20 * r)}
  have hA0 : IsPreconnected (A 0) := by
    have h0 : A 0 = {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} := by
      ext z; simp only [A, T, Nat.cast_zero, zero_mul, mem_ofPred_eq, mem_union, mem_sdiff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Or.inl h, h⟩⟩
    rw [h0]; exact isPreconnected_halfSpace_lt 0
  have hbase : (!₂[16 * (n : ℝ) * r + 4 * r, -1] : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ m : ℕ, A m := by
    rw [mem_iInter]; intro m
    refine ⟨Or.inl (by simp), ?_⟩
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * (20 * r) := by positivity
    simp only [vec2_one]; linarith
  have hcov : (⋃ m : ℕ, A m) = T := by
    ext z; simp only [mem_iUnion, A, mem_ofPred_eq]
    exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦
      let ⟨m, hm⟩ := exists_nat_gt (z 1 / (20 * r))
      ⟨m, hz, (div_lt_iff₀ (by positivity)).mp hm⟩⟩
  have hseg_in : ∀ (u v : EuclideanSpace ℝ (Fin 2)),
      16 * (n : ℝ) * r < u 0 → u 0 < (16 * (n : ℝ) + 8) * r →
      16 * (n : ℝ) * r < v 0 → v 0 < (16 * (n : ℝ) + 8) * r →
      u 1 < w → v 1 < w →
      (∀ q ∈ S, ∀ z ∈ segment ℝ u v, 4 * r < supNorm (z - q)) →
      segment ℝ u v ⊆ T := fun u v hu0 hu1 hv0 hv1 huw hvw havoid z hz ↦ by
    have hc0 := coord_mem_segment hz 0; have hc1 := coord_mem_segment hz 1
    right; refine ⟨⟨lt_min hu0 hv0 |>.trans_le hc0.1, hc0.2.trans_lt (max_lt hu1 hv1),
      hc1.2.trans_lt (max_lt huw hvw)⟩, ?_⟩
    simp only [mem_iUnion, mem_ofPred_eq, not_exists]
    intro q hq; linarith [havoid q hq z hz]
  have hstep : ∀ m : ℕ, IsPreconnected (A m) → IsPreconnected (A (m + 1)) := fun m hAm ↦ by
    classical
    have hAm_sub : A m ⊆ A (m + 1) := fun z ⟨hz, hzm⟩ ↦ ⟨hz, by push_cast; linarith⟩
    have hconn_z : ∀ z ∈ A (m + 1), ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
        IsPreconnected C ∧ z ∈ C ∧ (C ∩ A m).Nonempty ∧ C ⊆ A (m + 1) := by
      intro z ⟨hzT, hzm1⟩
      by_cases hzm : z 1 < (m : ℝ) * (20 * r)
      · exact ⟨A m, hAm, ⟨hzT, hzm⟩, ⟨z, ⟨hzT, hzm⟩, ⟨hzT, hzm⟩⟩, hAm_sub⟩
      · push Not at hzm
        have hz_n0 : ¬ z 1 < 0 := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) * (20 * r) := by positivity
          linarith
        have hz_box : 16 * (n : ℝ) * r < z 0 ∧ z 0 < (16 * (n : ℝ) + 8) * r ∧ z 1 < w ∧
            ∀ q ∈ S, 4 * r < supNorm (z - q) := by
          rcases hzT with h | ⟨h1, h2⟩
          · exact (hz_n0 h).elim
          · simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at h2
            exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
        let y_bot : ℝ := (m : ℝ) * (20 * r) - r
        have hbot_lt : y_bot < (m : ℝ) * (20 * r) := by dsimp only [y_bot]; linarith
        have hbot_w : y_bot < w := by linarith [hz_box.2.2.1]
        have hzm1' : z 1 < ((m : ℝ) + 1) * (20 * r) := by
          simpa [Nat.cast_add, Nat.cast_one] using hzm1
        have hband_uniq : ∀ q₁ ∈ S, ∀ q₂ ∈ S,
            16 * (n : ℝ) * r - 4 * r < q₁ 0 → q₁ 0 < (16 * (n : ℝ) + 8) * r + 4 * r →
            y_bot - 4 * r ≤ q₁ 1 → q₁ 1 ≤ ((m : ℝ) + 1) * (20 * r) + 4 * r →
            16 * (n : ℝ) * r - 4 * r < q₂ 0 → q₂ 0 < (16 * (n : ℝ) + 8) * r + 4 * r →
            y_bot - 4 * r ≤ q₂ 1 → q₂ 1 ≤ ((m : ℝ) + 1) * (20 * r) + 4 * r → q₁ = q₂ := by
          intro q₁ hq₁ q₂ hq₂ a1 b1 c1 d1 a2 b2 c2 d2
          by_contra hne
          have hsep := hS_sep q₁ hq₁ q₂ hq₂ hne
          have hd0 : |q₁ 0 - q₂ 0| ≤ 16 * r := abs_le.mpr ⟨by linarith, by linarith⟩
          have hd1 : |q₁ 1 - q₂ 1| ≤ 29 * r :=
            abs_le.mpr ⟨by dsimp only [y_bot] at c1 c2; linarith,
              by dsimp only [y_bot] at c1 c2; linarith⟩
          have hsup : supNorm (q₁ - q₂) ≤ 29 * r := by
            rw [supNorm_def]; simp only [PiLp.sub_apply]
            exact max_le (by linarith) hd1
          have hsq2 : Real.sqrt 2 ≤ 2 :=
            le_of_sq_le_sq (by rw [Real.sq_sqrt zero_le_two]; norm_num) two_pos.le
          have hn : dist q₁ q₂ ≤ 2 * (29 * r) := by
            rw [dist_eq_norm]
            exact (norm_le_sqrt_two_mul_supNorm _).trans (by nlinarith [Real.sqrt_nonneg 2])
          linarith
        have hvseg_ok : ∀ (x₀ y₀ : ℝ) (q_bad : EuclideanSpace ℝ (Fin 2)),
            16 * (n : ℝ) * r < x₀ → x₀ < (16 * (n : ℝ) + 8) * r → y_bot ≤ y₀ →
            y₀ < ((m : ℝ) + 1) * (20 * r) → y₀ < w →
            (∀ q ∈ S, q ≠ q_bad → ∀ u : EuclideanSpace ℝ (Fin 2),
              u 0 = x₀ → y_bot ≤ u 1 → u 1 ≤ y₀ → 4 * r < supNorm (u - q)) →
            (q_bad ∈ S → ∀ u : EuclideanSpace ℝ (Fin 2),
              u 0 = x₀ → y_bot ≤ u 1 → u 1 ≤ y₀ → 4 * r < supNorm (u - q_bad)) →
            segment ℝ (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) !₂[x₀, y_bot] ⊆ A (m + 1) ∧
              (!₂[x₀, y_bot] : EuclideanSpace ℝ (Fin 2)) ∈ A m := by
          intro x₀ y₀ qb hx0 hx1 hyb hym1 hyw hother hqb
          have hav : ∀ q ∈ S, ∀ u ∈ segment ℝ (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2))
              !₂[x₀, y_bot], 4 * r < supNorm (u - q) := fun q hq u hu ↦ by
            have hc0 := coord_mem_segment hu 0; have hc1 := coord_mem_segment hu 1
            simp only [vec2_zero, vec2_one, min_self, max_self, min_eq_right hyb,
              max_eq_left hyb] at hc0 hc1
            have hu0_eq : u 0 = x₀ := le_antisymm hc0.2 hc0.1
            exact if h : q = qb then h ▸ hqb (h ▸ hq) u hu0_eq hc1.1 hc1.2
              else hother q hq h u hu0_eq hc1.1 hc1.2
          have hsubT := hseg_in !₂[x₀, y₀] !₂[x₀, y_bot] hx0 hx1 hx0 hx1 hyw hbot_w hav
          refine ⟨fun u hu ↦ ⟨hsubT hu, ?_⟩, ⟨hsubT (right_mem_segment _ _ _), hbot_lt⟩⟩
          have hc1 := (coord_mem_segment hu 1).2
          simp only [vec2_one, max_eq_left hyb] at hc1
          exact hc1.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hym1)
        by_cases hobs : ∃ q ∈ S, 16 * (n : ℝ) * r - 4 * r < q 0 ∧
            q 0 < (16 * (n : ℝ) + 8) * r + 4 * r ∧
            y_bot - 4 * r ≤ q 1 ∧ q 1 ≤ ((m : ℝ) + 1) * (20 * r) + 4 * r
        · obtain ⟨q₀, hq₀S, hq0a, hq0b, hq1a, hq1b⟩ := hobs
          have hno_other : ∀ q ∈ S, q ≠ q₀ → ∀ u : EuclideanSpace ℝ (Fin 2),
              16 * (n : ℝ) * r < u 0 → u 0 < (16 * (n : ℝ) + 8) * r →
              y_bot ≤ u 1 → u 1 < ((m : ℝ) + 1) * (20 * r) → 4 * r < supNorm (u - q) := by
            intro q hq hne u hu0 hu1 huy0 huy1; by_contra hle; push Not at hle
            have h0 : |u 0 - q 0| ≤ 4 * r := by
              simpa [PiLp.sub_apply] using (abs_apply_le_supNorm (u - q) 0).trans hle
            have h1 : |u 1 - q 1| ≤ 4 * r := by
              simpa [PiLp.sub_apply] using (abs_apply_le_supNorm (u - q) 1).trans hle
            exact hne (hband_uniq q hq q₀ hq₀S
              (by linarith [(abs_le.mp h0).1, (abs_le.mp h0).2])
              (by linarith [(abs_le.mp h0).1, (abs_le.mp h0).2])
              (by linarith [(abs_le.mp h1).1, (abs_le.mp h1).2])
              (by linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]) hq0a hq0b hq1a hq1b)
          by_cases hbelow : z 1 < q₀ 1 - 4 * r
          · have hv := hvseg_ok (z 0) (z 1) q₀ hz_box.1 hz_box.2.1 (by dsimp only [y_bot]; linarith)
              hzm1' hz_box.2.2.1
              (fun q hq hne u hu0 hu1_lo hu1_hi ↦ hno_other q hq hne u
                (hu0 ▸ hz_box.1) (hu0 ▸ hz_box.2.1) hu1_lo (hu1_hi.trans_lt hzm1'))
              (fun _ u _ _ hu1_hi ↦ lt_of_lt_of_le (by
                rw [PiLp.sub_apply, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
                (abs_apply_le_supNorm (u - q₀) 1))
            have hz_eq : (!₂[z 0, z 1] : EuclideanSpace ℝ (Fin 2)) = z := by
              ext i; fin_cases i <;> rfl
            rw [hz_eq] at hv
            exact ⟨segment ℝ z !₂[z 0, y_bot], (convex_segment _ _).isPreconnected,
              left_mem_segment _ _ _, ⟨!₂[z 0, y_bot], right_mem_segment _ _ _, hv.2⟩, hv.1⟩
          · push Not at hbelow
            obtain ⟨k₁, hk₁_ndiv, hq0_eq⟩ := hS_lat q₀ hq₀S
            have hk₁_rng : 16 * n - 3 ≤ k₁ ∧ k₁ ≤ 16 * n + 11 := by
              rw [hq0_eq] at hq0a hq0b
              have ha : (16 * n - 4 : ℝ) < (k₁ : ℝ) := by nlinarith
              have hb : (k₁ : ℝ) < (16 * n + 12 : ℝ) := by nlinarith
              have ha' : 16 * n - 4 < k₁ := by exact_mod_cast ha
              have hb' : k₁ < 16 * n + 12 := by exact_mod_cast hb
              omega
            have hcorr : ∃ xc : ℝ, 16 * (n : ℝ) * r < xc ∧ xc < (16 * (n : ℝ) + 8) * r ∧
                4 * r < |xc - q₀ 0| ∧
                (∀ u ∈ segment ℝ z (!₂[xc, z 1] : EuclideanSpace ℝ (Fin 2)),
                  4 * r < supNorm (u - q₀)) := by
              have hside : 4 * r < |z 0 - q₀ 0| ∨ 4 * r < |z 1 - q₀ 1| := by
                have hs := lt_max_iff.mp (hz_box.2.2.2 q₀ hq₀S)
                simpa only [PiLp.sub_apply] using hs
              by_cases htop : 4 * r < |z 1 - q₀ 1|
              · have h1_gt : q₀ 1 + 4 * r < z 1 := by
                  rcases lt_abs.mp htop with h | h <;> linarith
                by_cases hk : k₁ ≤ 16 * n + 3
                · refine ⟨(16 * (n : ℝ) + 15 / 2) * r, by linarith, by linarith, ?_, fun u hu ↦ ?_⟩
                  · have hk' : (k₁ : ℝ) ≤ 16 * (n : ℝ) + 3 := by exact_mod_cast hk
                    have hq0_le : q₀ 0 ≤ (16 * (n : ℝ) + 3) * r :=
                      hq0_eq ▸ mul_le_mul_of_nonneg_right hk' hr.le
                    rw [abs_of_pos (by linarith)]; linarith
                  · have hu1 := coord_mem_segment hu 1
                    simp only [vec2_one, min_self, max_self] at hu1
                    exact lt_of_lt_of_le (by
                      rw [PiLp.sub_apply, abs_of_pos (by linarith)]; linarith)
                      (abs_apply_le_supNorm (u - q₀) 1)
                · refine ⟨(16 * (n : ℝ) + 1 / 2) * r, by linarith, by linarith, ?_, fun u hu ↦ ?_⟩
                  · have hk' : 16 * (n : ℝ) + 5 ≤ (k₁ : ℝ) := by
                      have : ¬ 4 ∣ k₁ := hk₁_ndiv; exact_mod_cast (by omega : 16 * n + 5 ≤ k₁)
                    have hq0_ge : (16 * (n : ℝ) + 5) * r ≤ q₀ 0 :=
                      hq0_eq ▸ mul_le_mul_of_nonneg_right hk' hr.le
                    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
                  · have hu1 := coord_mem_segment hu 1
                    simp only [vec2_one, min_self, max_self] at hu1
                    exact lt_of_lt_of_le (by
                      rw [PiLp.sub_apply, abs_of_pos (by linarith)]; linarith)
                      (abs_apply_le_supNorm (u - q₀) 1)
              · have hx_gt : 4 * r < |z 0 - q₀ 0| := hside.resolve_right htop
                rcases lt_abs.mp hx_gt with hR | hL
                · have hq0_le3 : q₀ 0 ≤ (16 * (n : ℝ) + 3) * r := by
                    have hlt4 : (k₁ : ℝ) * r < (16 * (n : ℝ) + 4) * r := by linarith [hq0_eq]
                    have h1 : (k₁ : ℝ) < 16 * (n : ℝ) + 4 := lt_of_mul_lt_mul_right hlt4 hr.le
                    have h2 : k₁ < 16 * n + 4 := by exact_mod_cast h1
                    have hk' : (k₁ : ℝ) ≤ 16 * (n : ℝ) + 3 := by
                      exact_mod_cast (by omega : k₁ ≤ 16 * n + 3)
                    exact hq0_eq ▸ mul_le_mul_of_nonneg_right hk' hr.le
                  refine ⟨(16 * (n : ℝ) + 15 / 2) * r, by linarith, by linarith, ?_, fun u hu ↦ ?_⟩
                  · rw [abs_of_pos (by linarith)]; linarith
                  · have hu0 := coord_mem_segment hu 0
                    simp only [vec2_zero] at hu0
                    have hxc : q₀ 0 + 4 * r < (16 * (n : ℝ) + 15 / 2) * r := by linarith
                    have hmin_lt := (lt_min (by linarith : q₀ 0 + 4 * r < z 0) hxc).trans_le hu0.1
                    exact lt_of_lt_of_le (by
                      rw [PiLp.sub_apply, abs_of_pos (by linarith)]; linarith)
                      (abs_apply_le_supNorm (u - q₀) 0)
                · have hq0_ge5 : (16 * (n : ℝ) + 5) * r ≤ q₀ 0 := by
                    have hgt4 : (16 * (n : ℝ) + 4) * r < (k₁ : ℝ) * r := by linarith [hq0_eq]
                    have h1 : 16 * (n : ℝ) + 4 < (k₁ : ℝ) := lt_of_mul_lt_mul_right hgt4 hr.le
                    have h2 : 16 * n + 4 < k₁ := by exact_mod_cast h1
                    have hk' : 16 * (n : ℝ) + 5 ≤ (k₁ : ℝ) := by
                      exact_mod_cast (by omega : 16 * n + 5 ≤ k₁)
                    exact hq0_eq ▸ mul_le_mul_of_nonneg_right hk' hr.le
                  refine ⟨(16 * (n : ℝ) + 1 / 2) * r, by linarith, by linarith, ?_, fun u hu ↦ ?_⟩
                  · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
                  · have hu0 := coord_mem_segment hu 0
                    simp only [vec2_zero] at hu0
                    have hxc : (16 * (n : ℝ) + 1 / 2) * r < q₀ 0 - 4 * r := by linarith
                    have hmax_lt := hu0.2.trans_lt (max_lt (by linarith : z 0 < q₀ 0 - 4 * r) hxc)
                    exact lt_of_lt_of_le (by
                      rw [PiLp.sub_apply, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
                      (abs_apply_le_supNorm (u - q₀) 0)
            obtain ⟨xc, hxc0, hxc1, hxc_far, hhoriz_q0⟩ := hcorr
            have hhoriz_sub :
                segment ℝ z (!₂[xc, z 1] : EuclideanSpace ℝ (Fin 2)) ⊆ A (m + 1) := by
              have hT := hseg_in z !₂[xc, z 1] hz_box.1 hz_box.2.1 hxc0 hxc1 hz_box.2.2.1
                hz_box.2.2.1 (fun q hq u hu ↦
                  if hq0 : q = q₀ then hq0 ▸ hhoriz_q0 u hu else by
                    have hu0 := coord_mem_segment hu 0; have hu1 := coord_mem_segment hu 1
                    simp only [vec2_zero, vec2_one, min_self, max_self] at hu0 hu1
                    exact hno_other q hq hq0 u
                      ((lt_min hz_box.1 hxc0).trans_le hu0.1)
                      (hu0.2.trans_lt (max_lt hz_box.2.1 hxc1))
                      (by dsimp only [y_bot]; linarith [hu1.1])
                      (by linarith [hu1.2]))
              refine fun u hu ↦ ⟨hT hu, ?_⟩
              have hu1 := (coord_mem_segment hu 1).2
              simp only [vec2_one, max_self] at hu1
              exact hu1.trans_lt hzm1
            have hv := hvseg_ok xc (z 1) q₀ hxc0 hxc1 (by dsimp only [y_bot]; linarith) hzm1'
              hz_box.2.2.1
              (fun q hq hne u hu0 hu1_lo hu1_hi ↦ hno_other q hq hne u
                (hu0 ▸ hxc0) (hu0 ▸ hxc1) hu1_lo (hu1_hi.trans_lt hzm1'))
              (fun _ u hu0 _ _ ↦ lt_of_lt_of_le (by rw [PiLp.sub_apply, hu0]; exact hxc_far)
                (abs_apply_le_supNorm (u - q₀) 0))
            exact ⟨segment ℝ z !₂[xc, z 1] ∪ segment ℝ !₂[xc, z 1] !₂[xc, y_bot],
              (convex_segment _ _).isPreconnected.union !₂[xc, z 1] (right_mem_segment _ _ _)
                (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected,
              Or.inl (left_mem_segment _ _ _),
              ⟨!₂[xc, y_bot], Or.inr (right_mem_segment _ _ _), hv.2⟩,
              union_subset hhoriz_sub hv.1⟩
        · have hall_avoid : ∀ q ∈ S, ∀ u : EuclideanSpace ℝ (Fin 2),
              u 0 = z 0 → y_bot ≤ u 1 → u 1 ≤ z 1 → 4 * r < supNorm (u - q) := by
            intro q hq u hu0 hu1_lo hu1_hi
            by_contra hle; push Not at hle
            have h0 : |u 0 - q 0| ≤ 4 * r := by
              simpa [PiLp.sub_apply] using (abs_apply_le_supNorm (u - q) 0).trans hle
            have h1 : |u 1 - q 1| ≤ 4 * r := by
              simpa [PiLp.sub_apply] using (abs_apply_le_supNorm (u - q) 1).trans hle
            exact hobs ⟨q, hq, by linarith [hz_box.1, (abs_le.mp h0).1, (abs_le.mp h0).2],
              by linarith [hz_box.2.1, (abs_le.mp h0).1, (abs_le.mp h0).2],
              by linarith [(abs_le.mp h1).1, (abs_le.mp h1).2],
              by linarith [hzm1', (abs_le.mp h1).1, (abs_le.mp h1).2]⟩
          have hv := hvseg_ok (z 0) (z 1) z hz_box.1 hz_box.2.1 (by dsimp only [y_bot]; linarith)
            hzm1' hz_box.2.2.1 (fun q hq _ ↦ hall_avoid q hq) (fun hq ↦ hall_avoid z hq)
          have hz_eq : (!₂[z 0, z 1] : EuclideanSpace ℝ (Fin 2)) = z := by
            ext i; fin_cases i <;> rfl
          rw [hz_eq] at hv
          exact ⟨segment ℝ z !₂[z 0, y_bot], (convex_segment _ _).isPreconnected,
            left_mem_segment _ _ _, ⟨!₂[z 0, y_bot], right_mem_segment _ _ _, hv.2⟩, hv.1⟩
    rw [show A (m + 1) = ⋃ z : A (m + 1), (A m ∪ (hconn_z z z.2).choose) by
      ext u; simp only [mem_iUnion, mem_union]
      exact ⟨fun hu ↦ ⟨⟨u, hu⟩, Or.inr (hconn_z u hu).choose_spec.2.1⟩,
        fun ⟨z, hu⟩ ↦ hu.elim (fun h ↦ hAm_sub h) (fun h ↦ (hconn_z z z.2).choose_spec.2.2.2 h)⟩]
    refine isPreconnected_iUnion ⟨!₂[16 * (n : ℝ) * r + 4 * r, -1], mem_iInter.mpr fun _ ↦
      Or.inl (mem_iInter.mp hbase m)⟩ fun z ↦ ?_
    obtain ⟨hC, _, hne, _⟩ := (hconn_z z z.2).choose_spec
    exact hAm.union' (inter_comm _ _ ▸ hne) hC
  have hAm : ∀ m : ℕ, IsPreconnected (A m) := fun m ↦ Nat.rec hA0 hstep m
  exact hcov ▸ isPreconnected_iUnion ⟨_, hbase⟩ hAm

/-- For `0 < s < 1 ≤ w`, any `s`-separated subset `X ⊆ ℝ × [s, w - s]`, and any subset `Y ⊆ X`,
there exists a globally symmetrically `(1200 * w / s)`-bi-Lipschitz curve `γ : ℝ → ℝ²` inside
`ℝ × [0, w]` satisfying `|γ t 0 - t| ≤ s / 4` and `2 * s / 100 ≤ dist x (γ t)` for all `t : ℝ` and
`x ∈ X`, whose complement `(range γ)ᶜ` is the disjoint union of the connected components `W_minus`
(containing `{z | z 1 < 0}`) and `W_plus` (containing `{z | w < z 1}`), with `Y ⊆ W_minus` and
`X \ Y ⊆ W_plus`. -/
theorem exists_separating_bilipschitz_curve {s w : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw : 1 ≤ w)
    {X Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hX_strip : X ⊆ {z : EuclideanSpace ℝ (Fin 2) | s ≤ z 1 ∧ z 1 ≤ w - s})
    (hX_sep : Metric.IsSeparatedBy s X) (hYX : Y ⊆ X) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      Metric.SymmBiLipschitzWith (1200 * w / s) γ ∧
      (∀ t : ℝ, |γ t 0 - t| ≤ s / 4 ∧ 0 ≤ γ t 1 ∧ γ t 1 ≤ w) ∧
      (∀ t : ℝ, ∀ x ∈ X, 2 * s / 100 ≤ dist x (γ t)) ∧
      let W_plus := connectedComponentIn (range γ)ᶜ !₂[0, w + 1]
      let W_minus := connectedComponentIn (range γ)ᶜ !₂[0, -1]
      {z : EuclideanSpace ℝ (Fin 2) | w < z 1} ⊆ W_plus ∧
      {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} ⊆ W_minus ∧
      Disjoint W_minus W_plus ∧
      W_minus ∪ W_plus = (range γ)ᶜ ∧
      Y ⊆ W_minus ∧
      X \ Y ⊆ W_plus := by
  classical
  set r := s / 100; set γ := sepGamma w r X Y
  have hr : 0 < r := by positivity
  have hw0 : 0 < w := by positivity
  have hγ_bl : Metric.SymmBiLipschitzWith (1200 * w / s) γ := by
    have h : Metric.SymmBiLipschitzWith (12 * (w / r)) γ :=
      symmBiLipschitzWith_sepGamma (Y := Y) hs0 hs1 hw hX_strip hX_sep
    rwa [show 12 * (w / r) = 1200 * w / s by simp only [r]; ring] at h
  have hγ_spec :
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        Disjoint (Icc (sepEntry w r x) (sepExit w r x)) (Icc (sepEntry w r y) (sepExit w r y))) ∧
      (∀ x ∈ X, ∀ t ∈ Icc (sepEntry w r x) (sepExit w r x),
        γ t = sepPhiDetour w r Y x t) ∧
      (∀ t, (∀ x ∈ X, t ∉ Ioo (sepEntry w r x) (sepExit w r x)) → γ t = sepPhi w r t) ∧
      (∀ x ∈ X, ∀ t, (∀ z ∈ X, z ≠ x → t ∉ Ioo (sepEntry w r z) (sepExit w r z)) →
        γ t = sepPhiDetour w r Y x t) :=
    sepGamma_eq_spec (Y := Y) hs0 hs1 hw hX_strip hX_sep
  obtain ⟨-, hmem, hout, -⟩ := hγ_spec
  have hγ_case : ∀ t : ℝ, γ t = sepPhi w r t ∨
      ∃ x ∈ X, t ∈ Icc (sepEntry w r x) (sepExit w r x) ∧ γ t = sepPhiDetour w r Y x t := by
    intro t
    by_cases h : ∃ x ∈ X, t ∈ Ioo (sepEntry w r x) (sepExit w r x)
    · obtain ⟨x, hx, htx⟩ := h
      exact Or.inr ⟨x, hx, Ioo_subset_Icc_self htx, hmem x hx t (Ioo_subset_Icc_self htx)⟩
    · push Not at h; exact Or.inl (hout t h)
  have hγ_strip : ∀ t : ℝ, |γ t 0 - t| ≤ s / 4 ∧ 0 ≤ γ t 1 ∧ γ t 1 ≤ w := fun t ↦ by
    have hphi := abs_sepPhi_zero_sub_le hw0 hr t
    rcases hγ_case t with heq | ⟨x, hx, htx, heq⟩
    · rw [heq]; exact ⟨by simp only [r] at hphi; linarith [hphi.1], hphi.2⟩
    · have hp_fr : sepPhiDetour w r Y x t ∈ frontier (sepSquare r x) :=
        ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.1 t htx).1
      have hp_disp : ‖sepPhiDetour w r Y x t - sepPhi w r t‖ ≤ 16 * r :=
        (sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.2.1 t
      have hd : |sepPhiDetour w r Y x t 0 - sepPhi w r t 0| ≤ 16 * r := by
        simpa [PiLp.sub_apply] using
          (abs_coord_le_norm (sepPhiDetour w r Y x t - sepPhi w r t) 0).trans hp_disp
      have hsq := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr x).1 hp_fr
      rw [mem_sepSquare_iff] at hsq
      have h1 : |sepPhiDetour w r Y x t 1 - sepAnchor r x 1| ≤ 4 * r := by
        simpa [PiLp.sub_apply] using
          (abs_apply_le_supNorm (sepPhiDetour w r Y x t - sepAnchor r x) 1).trans hsq
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hq1_lo, hq1_hi, -⟩ :=
        sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hx)
      have hq1_lo' : 99 * r ≤ sepAnchor r x 1 := hq1_lo
      have hq1_hi' : sepAnchor r x 1 ≤ w - 99 * r := hq1_hi
      rw [heq]
      refine ⟨?_, by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      have htr : |sepPhiDetour w r Y x t 0 - t| ≤
          |sepPhiDetour w r Y x t 0 - sepPhi w r t 0| + |sepPhi w r t 0 - t| := by
        simpa [sub_add_sub_cancel] using abs_add_le (sepPhiDetour w r Y x t 0 - sepPhi w r t 0)
          (sepPhi w r t 0 - t)
      have hs_eq : s = 100 * r := by simp only [r]; ring
      linarith [hphi.1]
  have hγ_away : ∀ t : ℝ, ∀ x ∈ X, 2 * s / 100 ≤ dist x (γ t) := by
    intro t x hx
    have hqx : dist x (sepAnchor r x) ≤ 2 * r := by
      rw [dist_comm, dist_eq_norm]
      exact (sepAnchor_spec hr x).2.2.1.trans (sepAnchor_spec hr x).2.2.2
    have hge4 : 4 * r ≤ supNorm (γ t - sepAnchor r x) := by
      rcases hγ_case t with heq | ⟨y, hy, hty, heq⟩
      · by_contra hlt; push Not at hlt
        have hmem_sq : sepPhi w r t ∈ sepSquare r x := heq ▸ mem_sepSquare_iff.mpr hlt.le
        have hprex : sepPhi w r ⁻¹' sepSquare r x = Icc (sepEntry w r x) (sepExit w r x) :=
          (sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hx)).2.2.1
        have ht_in : t ∈ Icc (sepEntry w r x) (sepExit w r x) := hprex ▸ mem_preimage.mpr hmem_sq
        have hfr : sepPhiDetour w r Y x t ∈ frontier (sepSquare r x) :=
          ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.1 t ht_in).1
        rw [(sepSquare_topology hr x).2.2, mem_ofPred_eq, ← hmem x hx t ht_in] at hfr
        linarith
      · by_cases hyx : y = x
        · subst hyx
          have hfr : sepPhiDetour w r Y y t ∈ frontier (sepSquare r y) :=
            ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hy)).2.1 t hty).1
          rw [(sepSquare_topology hr y).2.2, mem_ofPred_eq, ← heq] at hfr; linarith
        · have hfr_y : sepPhiDetour w r Y y t ∈ frontier (sepSquare r y) :=
            ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hy)).2.1 t hty).1
          have hfr := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr y).1 hfr_y
          rw [← heq] at hfr
          by_contra hlt; push Not at hlt
          have hd := dist_sepSquare_gt_eighty_mul hs0 hX_sep hx hy (Ne.symm hyx)
            (mem_sepSquare_iff.mpr hlt.le) hfr
          simp only [dist_self] at hd; linarith
    have hn : 4 * r ≤ dist (γ t) (sepAnchor r x) := by
      rw [dist_eq_norm]; exact hge4.trans (supNorm_le_norm _)
    have htri := dist_triangle (γ t) x (sepAnchor r x); rw [dist_comm (γ t) x] at htri
    rw [show 2 * s / 100 = 2 * r by simp only [r]; ring]; linarith
  have hbot_sub : {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} ⊆ (range γ)ᶜ := by
    rintro z hz ⟨t, rfl⟩; simp only [mem_ofPred_eq] at hz; linarith [(hγ_strip t).2.1, hz]
  have htop_sub : {z : EuclideanSpace ℝ (Fin 2) | w < z 1} ⊆ (range γ)ᶜ := by
    rintro z hz ⟨t, rfl⟩; simp only [mem_ofPred_eq] at hz; linarith [(hγ_strip t).2.2, hz]
  set W_plus := connectedComponentIn (range γ)ᶜ !₂[0, w + 1]
  set W_minus := connectedComponentIn (range γ)ᶜ !₂[0, -1]
  have hW_plus_top : {z : EuclideanSpace ℝ (Fin 2) | w < z 1} ⊆ W_plus :=
    (isPreconnected_halfSpace_gt w).subset_connectedComponentIn (by simp) htop_sub
  have hW_minus_bot : {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} ⊆ W_minus :=
    (isPreconnected_halfSpace_lt 0).subset_connectedComponentIn (by simp) hbot_sub
  have hS_lat : ∀ q ∈ sepAnchor r '' X, ∃ k₁ : ℤ, ¬ 4 ∣ k₁ ∧ q 0 = (k₁ : ℝ) * r := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨_, (sepAnchor_int_coords hr x).1, (sepAnchor_int_coords hr x).2.1⟩
  have hS_sep : ∀ q₁ ∈ sepAnchor r '' X, ∀ q₂ ∈ sepAnchor r '' X,
      q₁ ≠ q₂ → 88 * r ≤ dist q₁ q₂ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
    have hsep : 100 * r ≤ dist x y := by linarith [hX_sep hx hy hxy, show s = 100 * r by ring]
    have hqx : dist x (sepAnchor r x) ≤ 2 * r := by
      rw [dist_comm, dist_eq_norm]
      exact (sepAnchor_spec hr x).2.2.1.trans (sepAnchor_spec hr x).2.2.2
    have hqy : dist (sepAnchor r y) y ≤ 2 * r := by
      rw [dist_eq_norm]
      exact (sepAnchor_spec hr y).2.2.1.trans (sepAnchor_spec hr y).2.2.2
    linarith [dist_triangle x (sepAnchor r x) y, dist_triangle (sepAnchor r x) (sepAnchor r y) y]
  have hphi_not_tooth : ∀ (n : ℤ) (t : ℝ),
      ¬ (16 * (n : ℝ) * r < sepPhi w r t 0 ∧ sepPhi w r t 0 < (16 * (n : ℝ) + 8) * r ∧
        sepPhi w r t 1 < w) ∧
      ¬ ((16 * (n : ℝ) + 8) * r < sepPhi w r t 0 ∧ sepPhi w r t 0 < (16 * (n : ℝ) + 16) * r ∧
        0 < sepPhi w r t 1) := by
    intro n t; obtain ⟨j, hj⟩ := (sepNode_step hw0 hr).2.2.2 t
    have hseg := (sepPhi_pwAffine_spec hw0 hr).2.2 j t hj
    obtain ⟨h0a, h0b, hodd, hj2, hj0⟩ := sepPhi_segment_coords hw0 hr j hseg
    constructor
    · rintro ⟨hl, hr', hw'⟩
      by_cases ho : j % 2 = 1
      · have h0 := hodd ho; rw [h0] at hl hr'
        have ha : (2 * n : ℝ) < (((j - 1) / 2 : ℤ) : ℝ) := by nlinarith
        have hb : (((j - 1) / 2 : ℤ) : ℝ) < (2 * n + 1 : ℝ) := by nlinarith
        have : 2 * n < (j - 1) / 2 := by exact_mod_cast ha
        have : (j - 1) / 2 < 2 * n + 1 := by exact_mod_cast hb
        omega
      · rcases (by omega : j % 4 = 2 ∨ j % 4 = 0) with h2 | h0
        · linarith [hj2 h2]
        · have ha : (2 * n : ℝ) < ((j / 2 : ℤ) : ℝ) := by nlinarith
          have hb : (((j - 1) / 2 : ℤ) : ℝ) < (2 * n + 1 : ℝ) := by nlinarith
          have : 2 * n < j / 2 := by exact_mod_cast ha
          have : (j - 1) / 2 < 2 * n + 1 := by exact_mod_cast hb
          omega
    · rintro ⟨hl, hr', h0'⟩
      by_cases ho : j % 2 = 1
      · have h0 := hodd ho; rw [h0] at hl hr'
        have ha : (2 * n + 1 : ℝ) < (((j - 1) / 2 : ℤ) : ℝ) := by nlinarith
        have hb : (((j - 1) / 2 : ℤ) : ℝ) < (2 * n + 2 : ℝ) := by nlinarith
        have : 2 * n + 1 < (j - 1) / 2 := by exact_mod_cast ha
        have : (j - 1) / 2 < 2 * n + 2 := by exact_mod_cast hb
        omega
      · rcases (by omega : j % 4 = 2 ∨ j % 4 = 0) with h2 | h0
        · have ha : (2 * n + 1 : ℝ) < ((j / 2 : ℤ) : ℝ) := by nlinarith
          have hb : (((j - 1) / 2 : ℤ) : ℝ) < (2 * n + 2 : ℝ) := by nlinarith
          have : 2 * n + 1 < j / 2 := by exact_mod_cast ha
          have : (j - 1) / 2 < 2 * n + 2 := by exact_mod_cast hb
          omega
        · linarith [hj0 h0]
  have hTdown_sub : ∀ n : ℤ,
      ({z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} ∪
        ({z : EuclideanSpace ℝ (Fin 2) |
            16 * (n : ℝ) * r < z 0 ∧ z 0 < (16 * (n : ℝ) + 8) * r ∧ z 1 < w} \
          ⋃ q ∈ sepAnchor r '' X, {z | supNorm (z - q) ≤ 4 * r})) ⊆ W_minus := fun n ↦ by
    refine (isPreconnected_toothDown hr n hS_lat hS_sep).subset_connectedComponentIn
      (Or.inl (by simp)) ?_
    rintro z (hz | ⟨hz_in, hz_out⟩)
    · exact hbot_sub hz
    · rintro ⟨t, rfl⟩
      rcases hγ_case t with heq | ⟨x, hx, htx, heq⟩
      · exact (hphi_not_tooth n t).1 (heq ▸ hz_in)
      · simp only [mem_iUnion, mem_image, mem_ofPred_eq, not_exists] at hz_out
        have hfr : sepPhiDetour w r Y x t ∈ frontier (sepSquare r x) :=
          ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.1 t htx).1
        have hsq := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr x).1 hfr
        rw [mem_sepSquare_iff, ← heq] at hsq
        exact hz_out (sepAnchor r x) ⟨x, hx, rfl⟩ hsq
  let σ_ref : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ !₂[z 0 + 8 * r, w - z 1]
  have hTup_sub : ∀ n : ℤ,
      ({z : EuclideanSpace ℝ (Fin 2) | w < z 1} ∪
        ({z : EuclideanSpace ℝ (Fin 2) |
            (16 * (n : ℝ) + 8) * r < z 0 ∧ z 0 < (16 * (n : ℝ) + 16) * r ∧ 0 < z 1} \
          ⋃ q ∈ sepAnchor r '' X, {z | supNorm (z - q) ≤ 4 * r})) ⊆ W_plus := fun n ↦ by
    set S' := (fun z : EuclideanSpace ℝ (Fin 2) ↦ !₂[z 0 - 8 * r, w - z 1]) '' (sepAnchor r '' X)
    have hS'_lat : ∀ q ∈ S', ∃ k₁ : ℤ, ¬ 4 ∣ k₁ ∧ q 0 = (k₁ : ℝ) * r := by
      rintro _ ⟨q, hq, rfl⟩; obtain ⟨k₁, hk1, hq0⟩ := hS_lat q hq
      exact ⟨k₁ - 8, by omega, by simp [hq0]; ring⟩
    have hS'_sep : ∀ q₁ ∈ S', ∀ q₂ ∈ S', q₁ ≠ q₂ → 88 * r ≤ dist q₁ q₂ := by
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
      have hne' : q₁ ≠ q₂ := fun h ↦ hne (by subst h; rfl)
      have heq : dist (!₂[q₁ 0 - 8 * r, w - q₁ 1] : EuclideanSpace ℝ (Fin 2))
          !₂[q₂ 0 - 8 * r, w - q₂ 1] = dist q₁ q₂ := by
        refine sq_eq_sq₀ dist_nonneg dist_nonneg |>.mp ?_
        rw [dist_eq_norm, dist_eq_norm, norm_sq_eq, norm_sq_eq]; simp; ring
      exact heq ▸ hS_sep q₁ hq₁ q₂ hq₂ hne'
    have hpre_up := (isPreconnected_toothDown (w := w) hr n hS'_lat hS'_sep).image σ_ref
      (by fun_prop : Continuous σ_ref).continuousOn
    have himg : σ_ref '' ({z | z 1 < 0} ∪ ({z | 16 * (n : ℝ) * r < z 0 ∧
          z 0 < (16 * (n : ℝ) + 8) * r ∧ z 1 < w} \ ⋃ q ∈ S', {z | supNorm (z - q) ≤ 4 * r})) =
        {z | w < z 1} ∪ ({z | (16 * (n : ℝ) + 8) * r < z 0 ∧
          z 0 < (16 * (n : ℝ) + 16) * r ∧ 0 < z 1} \
          ⋃ q ∈ sepAnchor r '' X, {z | supNorm (z - q) ≤ 4 * r}) := by
      ext z; constructor
      · rintro ⟨u, hu | ⟨hu1, hu2⟩, rfl⟩
        · simp only [mem_ofPred_eq] at hu
          exact Or.inl (by simp only [mem_ofPred_eq, σ_ref, vec2_one]; linarith)
        · refine Or.inr ⟨⟨by simp only [σ_ref, vec2_zero]; linarith [hu1.1],
            by simp only [σ_ref, vec2_zero]; linarith [hu1.2.1],
            by simp only [σ_ref, vec2_one]; linarith [hu1.2.2]⟩, ?_⟩
          simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hu2 ⊢
          intro q hq hle
          apply hu2 !₂[q 0 - 8 * r, w - q 1] ⟨q, hq, rfl⟩
          rw [supNorm_def] at hle ⊢; simp only [σ_ref, PiLp.sub_apply, vec2_zero, vec2_one] at hle ⊢
          rwa [show u 0 - (q 0 - 8 * r) = u 0 + 8 * r - q 0 by ring,
            show u 1 - (w - q 1) = -(w - u 1 - q 1) by ring, abs_neg]
      · intro hz; refine ⟨!₂[z 0 - 8 * r, w - z 1], ?_, by ext i; fin_cases i <;> simp [σ_ref]⟩
        rcases hz with hz | ⟨hz1, hz2⟩
        · simp only [mem_ofPred_eq] at hz
          exact Or.inl (by simp only [mem_ofPred_eq, vec2_one]; linarith)
        · refine Or.inr ⟨⟨by simp only [vec2_zero]; linarith [hz1.1],
            by simp only [vec2_zero]; linarith [hz1.2.1],
            by simp only [vec2_one]; linarith [hz1.2.2]⟩, ?_⟩
          simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hz2 ⊢
          rintro _ ⟨q, hq, rfl⟩ hle; apply hz2 q hq
          rw [supNorm_def] at hle ⊢; simp only [PiLp.sub_apply, vec2_zero, vec2_one] at hle ⊢
          rwa [show z 0 - 8 * r - (q 0 - 8 * r) = z 0 - q 0 by ring,
            show w - z 1 - (w - q 1) = -(z 1 - q 1) by ring, abs_neg] at hle
    rw [himg] at hpre_up
    refine hpre_up.subset_connectedComponentIn (Or.inl (by simp)) ?_
    rintro z (hz | ⟨hz_in, hz_out⟩)
    · exact htop_sub hz
    · rintro ⟨t, rfl⟩
      rcases hγ_case t with heq | ⟨x, hx, htx, heq⟩
      · exact (hphi_not_tooth n t).2 (heq ▸ hz_in)
      · simp only [mem_iUnion, mem_image, mem_ofPred_eq, not_exists] at hz_out
        have hfr : sepPhiDetour w r Y x t ∈ frontier (sepSquare r x) :=
          ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.1 t htx).1
        have hsq := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr x).1 hfr
        rw [mem_sepSquare_iff, ← heq] at hsq
        exact hz_out (sepAnchor r x) ⟨x, hx, rfl⟩ hsq
  have hbot_seg_mem : ∀ x₀ ∈ Icc (8 * r) (16 * r), (!₂[x₀, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      range γ := fun x₀ hx₀ ↦ by
    obtain ⟨t, -, ht_eq⟩ := exists_mem_Icc_sepNode_three_four_eq hw0 hr hx₀
    have ht_out : ∀ x ∈ X, t ∉ Ioo (sepEntry w r x) (sepExit w r x) := fun x hx ht_in ↦ by
      obtain ⟨-, -, hprex, -, -, -, -, -, -, -, hq1_lo, -, -⟩ :=
        sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hx)
      have hsq : sepPhi w r t ∈ sepSquare r x :=
        mem_preimage.mp (by
          rw [show sepPhi w r ⁻¹' sepSquare r x = _ from hprex]
          exact Ioo_subset_Icc_self ht_in)
      rw [mem_sepSquare_iff, ht_eq] at hsq
      have h2 : |(0 : ℝ) - sepAnchor r x 1| ≤ 4 * r := by
        simpa [PiLp.sub_apply, vec2_one] using
          (abs_apply_le_supNorm (!₂[x₀, 0] - sepAnchor r x) 1).trans hsq
      have hq1_lo' : 99 * r ≤ sepAnchor r x 1 := hq1_lo
      linarith [(abs_le.mp h2).1]
    exact ⟨t, by rw [hout t ht_out, ht_eq]⟩
  have hcomp_eq : Disjoint W_minus W_plus ∧ W_minus ∪ W_plus = (range γ)ᶜ := by
    obtain ⟨_, _, W1, W2, _, _, hO1, hO2, hC1, hC2, _, _, _, _, hD12, hU12, hfr1, hfr2⟩ :=
      EuclideanSpace.exists_compl_components_of_symmBiLipschitzWith hγ_bl
    have hcomp : ∀ z ∈ (range γ)ᶜ, connectedComponentIn (range γ)ᶜ z = W1 ∨
        connectedComponentIn (range γ)ᶜ z = W2 := fun z hz ↦ by
      rcases (hU12.symm ▸ hz) with hz1 | hz2
      · left; exact subset_antisymm
          (isPreconnected_connectedComponentIn.subset_left_of_subset_union hO1 hO2 hD12
            (hU12 ▸ connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn hz, hz1⟩)
          (hC1.isPreconnected.subset_connectedComponentIn hz1 (hU12 ▸ subset_union_left))
      · right; exact subset_antisymm
          (isPreconnected_connectedComponentIn.subset_left_of_subset_union hO2 hO1 hD12.symm
            (by rw [union_comm, hU12]; exact connectedComponentIn_subset _ _)
            ⟨z, mem_connectedComponentIn hz, hz2⟩)
          (hC2.isPreconnected.subset_connectedComponentIn hz2 (hU12 ▸ subset_union_right))
    have hne_W : W_minus ≠ W_plus := by
      intro heq
      have hother : ∃ W : Set (EuclideanSpace ℝ (Fin 2)), IsOpen W ∧ Disjoint W W_minus ∧
          W ⊆ (range γ)ᶜ ∧ frontier W = range γ := by
        rcases hcomp !₂[0, -1] (hbot_sub (by simp)) with h1 | h2
        · refine ⟨W2, hO2, ?_, hU12 ▸ subset_union_right, hfr2⟩
          rw [show W_minus = W1 from h1]; exact hD12.symm
        · refine ⟨W1, hO1, ?_, hU12 ▸ subset_union_left, hfr1⟩
          rw [show W_minus = W2 from h2]; exact hD12
      obtain ⟨W, _, hDW, hW_compl, hfrW⟩ := hother
      have hz_mem : (!₂[12 * r, 0] : EuclideanSpace ℝ (Fin 2)) ∈ range γ :=
        hbot_seg_mem (12 * r) ⟨by linarith, by linarith⟩
      have hcl : (!₂[12 * r, 0] : EuclideanSpace ℝ (Fin 2)) ∈ closure W := (hfrW ▸ hz_mem).1
      obtain ⟨z, hzW, hzB⟩ := Metric.mem_closure_iff.mp hcl r hr
      rw [dist_comm, dist_eq_norm] at hzB
      have hzd0 : |z 0 - 12 * r| < r := by
        simpa [PiLp.sub_apply, vec2_zero] using
          (abs_coord_le_norm (z - !₂[12 * r, 0]) 0).trans_lt hzB
      have hzd1 : |z 1| < r := by
        simpa [PiLp.sub_apply, vec2_one] using
          (abs_coord_le_norm (z - !₂[12 * r, 0]) 1).trans_lt hzB
      have hz_n0 : ¬ z 1 < 0 := fun h ↦ Set.disjoint_left.mp hDW hzW (hW_minus_bot h)
      have hz_ne0 : z 1 ≠ 0 := fun hz0 ↦ by
        have hz_eq : z = !₂[z 0, 0] := by ext i; fin_cases i <;> [rfl; exact hz0]
        have hmem_r : z ∈ range γ := hz_eq ▸ hbot_seg_mem (z 0)
          ⟨by linarith [(abs_lt.mp hzd0).1], by linarith [(abs_lt.mp hzd0).2]⟩
        exact hW_compl hzW hmem_r
      have hz_up : z ∈ W_plus := hTup_sub 0 (Or.inr ⟨⟨by
            simp only [Int.cast_zero, mul_zero, zero_add]; linarith [(abs_lt.mp hzd0).1],
          by simp only [Int.cast_zero, mul_zero, zero_add]; linarith [(abs_lt.mp hzd0).2],
          lt_of_le_of_ne (le_of_not_gt hz_n0) (Ne.symm hz_ne0)⟩, by
          simp only [mem_iUnion, mem_image, mem_ofPred_eq, not_exists]
          rintro _ ⟨x, hx, rfl⟩ hle
          have h1 : |z 1 - sepAnchor r x 1| ≤ 4 * r := by
            simpa [PiLp.sub_apply] using (abs_apply_le_supNorm (z - sepAnchor r x) 1).trans hle
          have hq1_lo : 99 * r ≤ sepAnchor r x 1 :=
            (sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hx)).2.2.2.2.2.2.2.2.2.2.1
          linarith [(abs_le.mp h1).1, (abs_lt.mp hzd1).2]⟩)
      exact Set.disjoint_left.mp hDW hzW (heq ▸ hz_up)
    rcases hcomp !₂[0, -1] (hbot_sub (by simp)) with hm1 | hm2 <;>
      rcases hcomp !₂[0, w + 1] (htop_sub (by simp)) with hp1 | hp2
    · exact (hne_W (hm1.trans hp1.symm)).elim
    · refine ⟨?_, ?_⟩
      · rw [show W_minus = W1 from hm1, show W_plus = W2 from hp2]; exact hD12
      · rw [show W_minus = W1 from hm1, show W_plus = W2 from hp2]; exact hU12
    · refine ⟨?_, ?_⟩
      · rw [show W_minus = W2 from hm2, show W_plus = W1 from hp1]; exact hD12.symm
      · rw [show W_minus = W2 from hm2, show W_plus = W1 from hp1, union_comm]; exact hU12
    · exact (hne_W (hm2.trans hp2.symm)).elim
  have hmem_comp : ∀ x ∈ X, (x ∈ Y → x ∈ W_minus) ∧ (x ∉ Y → x ∈ W_plus) := fun x hx ↦ by
    set k := (⌊sepAnchor r x 0 / r⌋ + 3) / 8; set σ := sepDetourDir r Y x
    set p_out : EuclideanSpace ℝ (Fin 2) := !₂[sepAnchor r x 0 - σ * (9 / 2 * r), sepAnchor r x 1]
    have hσ_cases : σ = 1 ∨ σ = -1 := sepDetourDir_cases r Y x
    obtain ⟨-, -, hprex, -, -, -, -, -, -, hq0_hi, hq1_lo, hq1_hi, hsep_other⟩ :=
      sepPhi_entry_exit_spec hs0 hs1 hw (hX_strip hx)
    have hprex' : sepPhi w r ⁻¹' sepSquare r x = Icc (sepEntry w r x) (sepExit w r x) := hprex
    have hq0_hi' : |sepAnchor r x 0 - 8 * (k : ℝ) * r| ≤ 3 * r := hq0_hi
    have hq1_lo' : 99 * r ≤ sepAnchor r x 1 := hq1_lo
    have hq1_hi' : sepAnchor r x 1 ≤ w - 99 * r := hq1_hi
    have hsep_other' : ∀ m : ℤ, m ≠ 2 * k →
        ∀ p ∈ segment ℝ (sepPhi w r (sepNode w r m)) (sepPhi w r (sepNode w r (m + 1))),
        ∀ z ∈ sepSquare r x, r ≤ dist p z := hsep_other
    have hseg_le2 : ∀ z ∈ segment ℝ x (sepAnchor r x), supNorm (z - sepAnchor r x) ≤ 2 * r := by
      intro z hz
      have hqx := (sepAnchor_spec hr x).2.2.1.trans (sepAnchor_spec hr x).2.2.2
      have h0 := coord_mem_segment hz 0; have h1' := coord_mem_segment hz 1
      have hx0 : |sepAnchor r x 0 - x 0| ≤ 2 * r := by
        simpa [PiLp.sub_apply] using (abs_coord_le_norm (sepAnchor r x - x) 0).trans hqx
      have hx1 : |sepAnchor r x 1 - x 1| ≤ 2 * r := by
        simpa [PiLp.sub_apply] using (abs_coord_le_norm (sepAnchor r x - x) 1).trans hqx
      rw [supNorm_def, max_le_iff]; simp only [PiLp.sub_apply]
      have hmin0 : sepAnchor r x 0 - 2 * r ≤ min (x 0) (sepAnchor r x 0) :=
        le_min (by linarith [(abs_le.mp hx0).2]) (by linarith)
      have hmax0 : max (x 0) (sepAnchor r x 0) ≤ sepAnchor r x 0 + 2 * r :=
        max_le (by linarith [(abs_le.mp hx0).1]) (by linarith)
      have hmin1 : sepAnchor r x 1 - 2 * r ≤ min (x 1) (sepAnchor r x 1) :=
        le_min (by linarith [(abs_le.mp hx1).2]) (by linarith)
      have hmax1 : max (x 1) (sepAnchor r x 1) ≤ sepAnchor r x 1 + 2 * r :=
        max_le (by linarith [(abs_le.mp hx1).1]) (by linarith)
      exact ⟨abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩,
        abs_le.mpr ⟨by linarith [h1'.1], by linarith [h1'.2]⟩⟩
    have hpath_sub :
        segment ℝ x (sepAnchor r x) ∪ segment ℝ (sepAnchor r x) p_out ⊆ (range γ)ᶜ := by
      rintro z hz ⟨t, rfl⟩
      have hz_near : supNorm (γ t - sepAnchor r x) ≤ 9 / 2 * r := by
        rcases hz with h1 | h2
        · exact (hseg_le2 (γ t) h1).trans (by linarith)
        · have h0 := coord_mem_segment h2 0; have h1' := coord_mem_segment h2 1
          simp only [p_out, vec2_zero, vec2_one, min_self, max_self] at h0 h1'
          rw [supNorm_def, max_le_iff, PiLp.sub_apply, PiLp.sub_apply, le_antisymm h1'.2 h1'.1,
            sub_self, abs_zero]
          refine ⟨?_, by positivity⟩
          rcases hσ_cases with hσ | hσ <;> simp only [hσ, one_mul, neg_one_mul] at h0
          · have hlo : sepAnchor r x 0 - 9 / 2 * r ≤
                min (sepAnchor r x 0) (sepAnchor r x 0 - 9 / 2 * r) :=
              le_min (by linarith) le_rfl
            have hhi : max (sepAnchor r x 0) (sepAnchor r x 0 - 9 / 2 * r) ≤
                sepAnchor r x 0 + 9 / 2 * r :=
              max_le (by linarith) (by linarith)
            exact abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
          · have hlo : sepAnchor r x 0 - 9 / 2 * r ≤
                min (sepAnchor r x 0) (sepAnchor r x 0 - -(9 / 2 * r)) :=
              le_min (by linarith) (by linarith)
            have hhi : max (sepAnchor r x 0) (sepAnchor r x 0 - -(9 / 2 * r)) ≤
                sepAnchor r x 0 + 9 / 2 * r :=
              max_le (by linarith) (by linarith)
            exact abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      rcases hγ_case t with heq | ⟨y, hy, hty, heq⟩
      · have hgt : 4 * r ≤ supNorm (γ t - sepAnchor r x) := by
          by_contra hlt; push Not at hlt
          have hsq : sepPhi w r t ∈ sepSquare r x := heq ▸ mem_sepSquare_iff.mpr hlt.le
          have ht_in : t ∈ Icc (sepEntry w r x) (sepExit w r x) := hprex' ▸ mem_preimage.mpr hsq
          have hfr : sepPhiDetour w r Y x t ∈ frontier (sepSquare r x) :=
            ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hx)).2.1 t ht_in).1
          rw [(sepSquare_topology hr x).2.2, mem_ofPred_eq, ← hmem x hx t ht_in] at hfr; linarith
        rcases hz with h1 | h2
        · linarith [hseg_le2 (γ t) h1]
        · have h0 := coord_mem_segment h2 0; have h1' := coord_mem_segment h2 1
          simp only [p_out, vec2_zero, vec2_one, min_self, max_self] at h0 h1'
          have hgt0 : 4 * r ≤ |γ t 0 - sepAnchor r x 0| := by
            rw [supNorm_def, PiLp.sub_apply, PiLp.sub_apply, le_antisymm h1'.2 h1'.1, sub_self,
              abs_zero, max_eq_left (abs_nonneg _)] at hgt; exact hgt
          have h_far_k : r / 2 ≤ |γ t 0 - 8 * (k : ℝ) * r| := by
            have hq3 := abs_le.mp hq0_hi'
            rcases le_abs.mp hgt0 with h | h <;>
              [exact le_trans (by linarith) (le_abs_self _);
               exact le_trans (by linarith) (neg_le_abs _)]
          obtain ⟨j, hj⟩ := (sepNode_step hw0 hr).2.2.2 t
          have hseg := (sepPhi_pwAffine_spec hw0 hr).2.2 j t hj
          by_cases hjk : j - 1 = 2 * k
          · have h0' := (sepPhi_segment_coords hw0 hr j hseg).2.2.1 (by omega)
            rw [← heq, show (j - 1) / 2 = k by omega] at h0'
            rw [h0', sub_self, abs_zero] at h_far_k; linarith
          · have hpt : sepPhi w r t ∈ segment ℝ (sepPhi w r (sepNode w r (j - 1)))
                (sepPhi w r (sepNode w r (j - 1 + 1))) := by simpa [sub_add_cancel] using hseg
            have hnear_sq : ∃ z₀ ∈ sepSquare r x, dist (sepPhi w r t) z₀ < r := by
              refine ⟨!₂[if sepAnchor r x 0 ≤ γ t 0 then sepAnchor r x 0 + 4 * r
                else sepAnchor r x 0 - 4 * r, sepAnchor r x 1], ?_, ?_⟩
              · rw [mem_sepSquare_iff, supNorm_def]
                simp only [PiLp.sub_apply, vec2_zero, vec2_one, sub_self, abs_zero]
                split_ifs
                · rw [add_sub_cancel_left, abs_of_pos (by positivity : 0 < 4 * r),
                    max_eq_left (by positivity)]
                · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity : 0 < 4 * r),
                    max_eq_left (by positivity)]
              · rw [← heq, dist_eq_norm, show (γ t - !₂[_, _] : EuclideanSpace ℝ (Fin 2)) =
                  !₂[γ t 0 - (if sepAnchor r x 0 ≤ γ t 0 then sepAnchor r x 0 + 4 * r
                    else sepAnchor r x 0 - 4 * r), 0] by
                  ext i; fin_cases i <;> [simp; simp [le_antisymm h1'.2 h1'.1]],
                  norm_vec2_zero_right]
                have hnear0 : |γ t 0 - sepAnchor r x 0| ≤ 9 / 2 * r := by
                  simpa [PiLp.sub_apply] using
                    (abs_apply_le_supNorm (γ t - sepAnchor r x) 0).trans hz_near
                have hnear0' := abs_le.mp hnear0
                split_ifs <;>
                  [rw [abs_of_nonneg (by rcases le_abs.mp hgt0 with h | h <;> linarith)];
                   rw [abs_of_nonpos (by rcases le_abs.mp hgt0 with h | h <;> linarith)]] <;>
                  linarith
            obtain ⟨z₀, hz₀, hdz⟩ := hnear_sq
            linarith [hsep_other' (j - 1) hjk (sepPhi w r t) hpt z₀ hz₀]
      · by_cases hyx : y = x
        · subst hyx
          have hdet_fr : sepPhiDetour w r Y y t ∈ frontier (sepSquare r y) :=
            ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hy)).2.1 t hty).1
          have hdet_sign : 0 ≤ σ * (sepPhiDetour w r Y y t 0 - 8 * (k : ℝ) * r) :=
            ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hy)).2.1 t hty).2
          have hfr : supNorm (γ t - sepAnchor r y) = 4 * r := by
            have hfr' := (sepSquare_topology hr y).2.2 ▸ hdet_fr
            rw [heq]; exact hfr'
          rcases hz with h1 | h2
          · linarith [hseg_le2 (γ t) h1]
          · have h0 := coord_mem_segment h2 0; have h1' := coord_mem_segment h2 1
            simp only [p_out, vec2_zero, vec2_one, min_self, max_self] at h0 h1'
            have hgt0 : |γ t 0 - sepAnchor r y 0| = 4 * r := by
              rwa [supNorm_def, PiLp.sub_apply, PiLp.sub_apply, le_antisymm h1'.2 h1'.1, sub_self,
                abs_zero, max_eq_left (abs_nonneg _)] at hfr
            have hsign : 0 ≤ σ * (γ t 0 - 8 * (k : ℝ) * r) := by rwa [heq]
            have hq3 := abs_le.mp hq0_hi'
            rcases hσ_cases with hσ | hσ <;> simp only [hσ, one_mul, neg_one_mul] at h0 hsign
            · have hle_q : γ t 0 ≤ sepAnchor r y 0 := h0.2.trans (max_le le_rfl (by linarith))
              rw [abs_of_nonpos (by linarith)] at hgt0; linarith
            · have hge_q : sepAnchor r y 0 ≤ γ t 0 := (le_min le_rfl (by linarith)).trans h0.1
              rw [abs_of_nonneg (by linarith)] at hgt0; linarith
        · have hy_fr : sepPhiDetour w r Y y t ∈ frontier (sepSquare r y) :=
            ((sepPhiDetour_props hs0 hs1 hw Y (hX_strip hy)).2.1 t hty).1
          have hy_sq := frontier_subset_iff_isClosed.mpr (sepSquare_topology hr y).1 hy_fr
          rw [← heq] at hy_sq
          have hd := dist_sepSquare_gt_eighty_mul hs0 hX_sep hx hy (Ne.symm hyx)
            (by rw [mem_sepSquare_iff, sub_self, supNorm_zero]; positivity) hy_sq
          have hd' : 80 * r < dist (sepAnchor r x) (γ t) := hd
          have hsq2 : Real.sqrt 2 ≤ 2 :=
            le_of_sq_le_sq (by rw [Real.sq_sqrt zero_le_two]; norm_num) two_pos.le
          have hcl : dist (sepAnchor r x) (γ t) ≤ 2 * (9 / 2 * r) := by
            rw [dist_comm, dist_eq_norm]
            exact (norm_le_sqrt_two_mul_supNorm _).trans (by nlinarith [Real.sqrt_nonneg 2])
          linarith
    have hpath_conn :
        IsPreconnected (segment ℝ x (sepAnchor r x) ∪ segment ℝ (sepAnchor r x) p_out) :=
      (convex_segment _ _).isPreconnected.union (sepAnchor r x) (right_mem_segment _ _ _)
        (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected
    have hp_out_not_sq : p_out ∉ ⋃ q ∈ sepAnchor r '' X, {z | supNorm (z - q) ≤ 4 * r} := by
      simp only [mem_iUnion, mem_image, mem_ofPred_eq, not_exists]
      rintro _ ⟨y, hy, rfl⟩ hle
      by_cases hyx : y = x
      · subst hyx
        simp only [p_out, supNorm_def, PiLp.sub_apply, vec2_zero, vec2_one, sub_sub_cancel_left,
          sub_self, abs_zero, abs_neg] at hle
        rw [max_eq_left (abs_nonneg _), abs_mul,
          abs_of_pos (by positivity : 0 < 9 / 2 * r)] at hle
        rcases hσ_cases with hσ | hσ <;> simp [hσ] at hle <;> linarith
      · have hd := dist_sepSquare_gt_eighty_mul hs0 hX_sep hx hy (Ne.symm hyx)
          (by rw [mem_sepSquare_iff, sub_self, supNorm_zero]; positivity)
          (mem_sepSquare_iff.mpr hle)
        have hd' : 80 * r < dist (sepAnchor r x) p_out := hd
        have hdp : dist (sepAnchor r x) p_out ≤ 9 / 2 * r := by
          rw [dist_eq_norm, show sepAnchor r x - p_out = !₂[σ * (9 / 2 * r), 0] by
            ext i; fin_cases i <;> simp [p_out], norm_vec2_zero_right, abs_mul,
            abs_of_pos (by positivity : 0 < 9 / 2 * r)]
          rcases hσ_cases with hσ | hσ <;> simp [hσ]
        linarith
    have hq3 := abs_le.mp hq0_hi'
    have hq1_w : 0 < sepAnchor r x 1 ∧ sepAnchor r x 1 < w :=
      ⟨by linarith [hq1_lo'], by linarith [hq1_hi']⟩
    constructor
    · intro hxY
      have hσ_mem : σ = if k % 2 = 0 then -1 else 1 := sepDetourDir_of_mem hxY
      have hp_in : p_out ∈ W_minus := hTdown_sub (k / 2)
        (Or.inr ⟨⟨?_, ?_, hq1_w.2⟩, hp_out_not_sq⟩)
      · have hceq : connectedComponentIn (range γ)ᶜ p_out = W_minus :=
          (connectedComponentIn_eq hp_in).symm
        rw [← hceq]
        exact hpath_conn.subset_connectedComponentIn (Or.inr (right_mem_segment _ _ _)) hpath_sub
          (Or.inl (left_mem_segment _ _ _))
      · change 16 * ((k / 2 : ℤ) : ℝ) * r < sepAnchor r x 0 - σ * (9 / 2 * r)
        rcases Int.even_or_odd' k with ⟨n, hn | hn⟩
        · have hσv : σ = -1 := by rw [hσ_mem, ite_eq_left (by omega)]
          have hk2 : (k / 2 : ℤ) = n := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hn
          rw [hkn] at hq3; rw [hσv, hk2]; simp only [neg_one_mul, sub_neg_eq_add]; linarith
        · have hσv : σ = 1 := by rw [hσ_mem, ite_eq_right (by omega)]
          have hk2 : (k / 2 : ℤ) = n := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
          rw [hkn] at hq3; rw [hσv, hk2]; simp only [one_mul]; linarith
      · change sepAnchor r x 0 - σ * (9 / 2 * r) < (16 * ((k / 2 : ℤ) : ℝ) + 8) * r
        rcases Int.even_or_odd' k with ⟨n, hn | hn⟩
        · have hσv : σ = -1 := by rw [hσ_mem, ite_eq_left (by omega)]
          have hk2 : (k / 2 : ℤ) = n := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hn
          rw [hkn] at hq3; rw [hσv, hk2]; simp only [neg_one_mul, sub_neg_eq_add]; linarith
        · have hσv : σ = 1 := by rw [hσ_mem, ite_eq_right (by omega)]
          have hk2 : (k / 2 : ℤ) = n := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
          rw [hkn] at hq3; rw [hσv, hk2]; simp only [one_mul]; linarith
    · intro hxY
      have hσ_nmem : σ = if k % 2 = 0 then 1 else -1 := sepDetourDir_of_notMem hxY
      have hp_in : p_out ∈ W_plus := hTup_sub ((k - 1) / 2)
        (Or.inr ⟨⟨?_, ?_, hq1_w.1⟩, hp_out_not_sq⟩)
      · have hceq : connectedComponentIn (range γ)ᶜ p_out = W_plus :=
          (connectedComponentIn_eq hp_in).symm
        rw [← hceq]
        exact hpath_conn.subset_connectedComponentIn (Or.inr (right_mem_segment _ _ _)) hpath_sub
          (Or.inl (left_mem_segment _ _ _))
      · change (16 * (((k - 1) / 2 : ℤ) : ℝ) + 8) * r < sepAnchor r x 0 - σ * (9 / 2 * r)
        rcases Int.even_or_odd' k with ⟨n, hn | hn⟩
        · have hσv : σ = 1 := by rw [hσ_nmem, ite_eq_left (by omega)]
          have hk2 : ((k - 1) / 2 : ℤ) = n - 1 := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hn
          rw [hkn] at hq3
          rw [hσv, hk2]; simp only [one_mul, Int.cast_sub, Int.cast_one]; linarith
        · have hσv : σ = -1 := by rw [hσ_nmem, ite_eq_right (by omega)]
          have hk2 : ((k - 1) / 2 : ℤ) = n := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
          rw [hkn] at hq3; rw [hσv, hk2]; simp only [neg_one_mul, sub_neg_eq_add]; linarith
      · change sepAnchor r x 0 - σ * (9 / 2 * r) < (16 * (((k - 1) / 2 : ℤ) : ℝ) + 16) * r
        rcases Int.even_or_odd' k with ⟨n, hn | hn⟩
        · have hσv : σ = 1 := by rw [hσ_nmem, ite_eq_left (by omega)]
          have hk2 : ((k - 1) / 2 : ℤ) = n - 1 := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hn
          rw [hkn] at hq3
          rw [hσv, hk2]; simp only [one_mul, Int.cast_sub, Int.cast_one]; linarith
        · have hσv : σ = -1 := by rw [hσ_nmem, ite_eq_right (by omega)]
          have hk2 : ((k - 1) / 2 : ℤ) = n := by omega
          have hkn : (k : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
          rw [hkn] at hq3; rw [hσv, hk2]; simp only [neg_one_mul, sub_neg_eq_add]; linarith
  exact ⟨γ, hγ_bl, hγ_strip, hγ_away, hW_plus_top, hW_minus_bot, hcomp_eq.1, hcomp_eq.2,
    fun y hy ↦ (hmem_comp y (hYX hy)).1 hy, fun x ⟨hx, hny⟩ ↦ (hmem_comp x hx).2 hny⟩

end Papers.arxiv_2410_22294
