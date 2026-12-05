module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.PowerLawFullMeasure

import Mathlib.Analysis.PSeries
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Mass Transference Principle and Inhomogeneous Jarník–Besicovitch Theorem (Theorem 1.14)

This module proves Levesley's Inhomogeneous Jarník–Besicovitch Theorem (Theorem 1.14) of
Chow–Yu, *Simultaneous and multiplicative Diophantine approximation
on missing-digit fractals* (`arXiv:2412.12070`), completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Beresnevich–Velani Mass Transference Principle (`mass_transference_principle_dimH`)**:
   for $k \ge 1$, $0 < s < k$, and balls $B(\mathbf{x}_i, r_i)$ in $\mathbb{R}^k$ with $r_i > 0$
   and $r_i \to 0$, if $\limsup_i B(\mathbf{x}_i, r_i^{s/k})$ has full Lebesgue measure in
   $[0, 1]^k$, then $\dim_{\mathrm{H}}([0, 1)^k \cap \limsup_i \overline{B}(\mathbf{x}_i, r_i))
   \ge s$. The proof constructs a nested Cantor family of well-separated balls via iterated finite
   Vitali extractions and verifies a Frostman finite-cover bound directly on the Hausdorff measure.
2. **Inhomogeneous Jarník–Besicovitch Theorem (`dimH_inhomSimulApproxSet_rpow`)**:
   for every $k \ge 1$, $t \ge 0$, and shift $\mathbf{y} \in \mathbb{R}^k$,
   $\dim_{\mathrm{H}}(W_k(n \mapsto n^{-t}, \mathbf{y})) = \min\{(k + 1)/(t + 1), k\}$.

## Main declarations

- `Papers.arxiv_2412_12070.mass_transference_principle_dimH`
- `Papers.arxiv_2412_12070.dimH_inhomSimulApproxSet_rpow`

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 704–713 (Theorem 1.14
`\label{LevesleyThm}`), proved self-containedly from the Beresnevich–Velani (2006) Mass
Transference Principle and `volume_inhomSimulApproxSet_rpow_eq_one`.
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Sup-norm ball geometry, volume, and Cantor-tree helpers -/

private lemma closedBall_eq_pi_Icc {k : ℕ} (c : Fin k → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Metric.closedBall c ρ = Set.pi Set.univ (fun j ↦ Set.Icc (c j - ρ) (c j + ρ)) := by
  ext z
  simp only [Metric.mem_closedBall, dist_pi_le_iff hρ, Real.dist_eq, abs_sub_le_iff,
    Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  constructor <;> intro h j <;> constructor <;> linarith [(h j).1, (h j).2]

private lemma ball_eq_pi_Ioo {k : ℕ} (c : Fin k → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.ball c ρ = Set.pi Set.univ (fun j ↦ Set.Ioo (c j - ρ) (c j + ρ)) := by
  ext z
  simp only [Metric.mem_ball, dist_pi_lt_iff hρ, Real.dist_eq, abs_sub_lt_iff,
    Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  constructor <;> intro h j <;> constructor <;> linarith [(h j).1, (h j).2]

private lemma volume_closedBall_pi {k : ℕ} (c : Fin k → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume : Measure (Fin k → ℝ)) (Metric.closedBall c ρ) = ENNReal.ofReal ((2 * ρ) ^ k) := by
  rw [closedBall_eq_pi_Icc c hρ]
  change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, show ∀ j : Fin k, c j + ρ - (c j - ρ) = 2 * ρ from fun _ ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma volume_ball_pi {k : ℕ} (c : Fin k → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ) = ENNReal.ofReal ((2 * ρ) ^ k) := by
  rw [ball_eq_pi_Ioo c hρ]
  change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo, show ∀ j : Fin k, c j + ρ - (c j - ρ) = 2 * ρ from fun _ ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma add_lt_dist_of_disjoint_closedBall {k : ℕ} {a b : Fin k → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.closedBall a r₁) (Metric.closedBall b r₂)) :
    r₁ + r₂ < dist a b := by
  by_contra hle; push Not at hle
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  let p : Fin k → ℝ := fun j ↦ (r₂ / (r₁ + r₂)) * a j + (r₁ / (r₁ + r₂)) * b j
  have hpa : p ∈ Metric.closedBall a r₁ := by
    rw [Metric.mem_closedBall, dist_pi_le_iff hr₁.le]; intro j; rw [Real.dist_eq]
    have hdiff : p j - a j = (r₁ / (r₁ + r₂)) * (b j - a j) := by
      dsimp only [p]; field_simp [hsum.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hr₁ hsum)]
    have hba : |b j - a j| ≤ r₁ + r₂ := by
      rw [← Real.dist_eq, dist_comm]; exact (dist_le_pi_dist a b j).trans hle
    exact (mul_le_mul_of_nonneg_left hba (by positivity)).trans_eq (div_mul_cancel₀ r₁ hsum.ne')
  have hpb : p ∈ Metric.closedBall b r₂ := by
    rw [Metric.mem_closedBall, dist_pi_le_iff hr₂.le]; intro j; rw [Real.dist_eq]
    have hdiff : p j - b j = (r₂ / (r₁ + r₂)) * (a j - b j) := by
      dsimp only [p]; field_simp [hsum.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hr₂ hsum)]
    have hab : |a j - b j| ≤ r₁ + r₂ := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist a b j).trans hle
    exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans_eq (div_mul_cancel₀ r₂ hsum.ne')
  exact Set.disjoint_left.mp hdisj hpa hpb

private lemma sum_biUnion_le_sum {ι β : Type*} [DecidableEq β] (s : Finset ι) (t : ι → Finset β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) ↦ hf b]
    linarith

private lemma sum_rpow_le_of_halving {α : Type*} {s : ℝ} (hs : 0 < s) (f : α → ℝ) (rd : α → ℕ) :
    ∀ (n : ℕ) (S : Finset α) {δ : ℝ}, S.card = n → 0 < δ →
      (∀ a ∈ S, 0 < f a ∧ f a ≤ δ) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → rd a ≠ rd b) →
      (∀ a ∈ S, ∀ b ∈ S, rd a < rd b → f b ≤ (1 / 2 : ℝ) * f a) →
      ∑ a ∈ S, f a ^ s ≤ δ ^ s / (1 - (1 / 2 : ℝ) ^ s) := by
  classical
  intro n; induction n with
  | zero =>
    intro S δ hcard hδ _ _ _
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    have hpow : (1 / 2 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
    exact div_nonneg (Real.rpow_nonneg hδ.le s) (sub_pos.mpr hpow).le
  | succ m ih =>
    intro S δ hcard hδ hf hinj hhalf
    obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image S rd (Finset.card_pos.mp (by omega))
    have hden : 0 < 1 - (1 / 2 : ℝ) ^ s :=
      sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hs)
    have hih := ih (S.erase a₀) (δ := (1 / 2 : ℝ) * δ)
      (by rw [Finset.card_erase_of_mem ha₀, hcard]; omega)
      (by positivity)
      (fun b hb ↦ by
        have hbS := Finset.mem_of_mem_erase hb
        have hlt : rd a₀ < rd b :=
          lt_of_le_of_ne (hmin b hbS) (hinj a₀ ha₀ b hbS (Finset.ne_of_mem_erase hb).symm)
        exact ⟨(hf b hbS).1, (hhalf a₀ ha₀ b hbS hlt).trans
          (mul_le_mul_of_nonneg_left (hf a₀ ha₀).2 (by norm_num))⟩)
      (fun a ha b hb ↦ hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      (fun a ha b hb ↦ hhalf a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    rw [← Finset.add_sum_erase S (fun a ↦ f a ^ s) ha₀]
    rw [Real.mul_rpow (by norm_num) hδ.le] at hih
    have hfa₀ : f a₀ ^ s ≤ δ ^ s := Real.rpow_le_rpow (hf a₀ ha₀).1.le (hf a₀ ha₀).2 hs.le
    calc f a₀ ^ s + ∑ b ∈ S.erase a₀, f b ^ s
        ≤ δ ^ s + (1 / 2 : ℝ) ^ s * δ ^ s / (1 - (1 / 2 : ℝ) ^ s) := add_le_add hfa₀ hih
      _ = δ ^ s / (1 - (1 / 2 : ℝ) ^ s) := by field_simp [hden.ne']; ring

private structure MtpBall (k : ℕ) where
  center : Fin k → ℝ
  rad : ℝ
  wt : ℝ

private noncomputable def mtpConst (k : ℕ) (s : ℝ) : ℝ :=
  (4 * (12 : ℝ) ^ k + 1) * (5 / 3 : ℝ) ^ k + 1 / (1 - (1 / 2 : ℝ) ^ s)

private lemma one_le_mtpConst (k : ℕ) {s : ℝ} (hs : 0 < s) : 1 ≤ mtpConst k s := by
  have hpow : (1 / 2 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  have h1 : 0 ≤ (4 * (12 : ℝ) ^ k + 1) * (5 / 3 : ℝ) ^ k := by positivity
  have h2 : 1 ≤ 1 / (1 - (1 / 2 : ℝ) ^ s) := by
    rw [le_div_iff₀ (sub_pos.mpr hpow), one_mul]
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) s]
  dsimp only [mtpConst]; linarith

private lemma mtp_extract_round {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 < s) (hsk : s < (k : ℝ))
    {x : ℕ → (Fin k → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : unitCubeLebesgue k
      (Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ (s / (k : ℝ)))) Filter.atTop) = 1)
    {c : Fin k → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hball_sub : Metric.ball c ρ ⊆ Set.Icc (0 : Fin k → ℝ) 1)
    {U : Set (Fin k → ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ Metric.ball c ρ)
    (hU_vol : ENNReal.ofReal (1 / 2) * (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ) ≤
      (volume : Measure (Fin k → ℝ)) U)
    (N : ℕ) {η_rad ε_vol : ℝ} (hη : 0 < η_rad) (hε : 0 < ε_vol) :
    let R : ℕ → ℝ := fun i ↦ r i ^ (s / (k : ℝ))
    ∃ G : Finset ℕ, G.Nonempty ∧
      (∀ i ∈ G, N ≤ i ∧ r i ≤ 1 ∧ R i < η_rad ∧ Metric.closedBall (x i) (3 * R i) ⊆ U) ∧
      (G : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.closedBall (x i) (3 * R i)) ∧
      (1 / (4 * (12 : ℝ) ^ k)) * ρ ^ k ≤ ∑ i ∈ G, r i ^ s ∧
      (volume : Measure (Fin k → ℝ)) (⋃ i ∈ G, Metric.closedBall (x i) (3 * r i)) ≤
        ENNReal.ofReal ε_vol * (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let R : ℕ → ℝ := fun i ↦ r i ^ (s / (k : ℝ))
  have hR_pos : ∀ i, 0 < R i := fun i ↦ Real.rpow_pos_of_pos (hr_pos i) _
  have hR_pow_k : ∀ i, R i ^ k = r i ^ s := fun i ↦ by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_pos i).le, div_mul_cancel₀ s hkR.ne']
  have hR_tendsto : Filter.Tendsto R Filter.atTop (𝓝 0) := by
    simpa [R, Real.zero_rpow (div_pos hs0 hkR).ne'] using
      hr_tendsto.rpow_const (Or.inr (div_pos hs0 hkR).le)
  have hks_pos : 0 < (k : ℝ) - s := sub_pos.mpr hsk
  have hrks_tendsto : Filter.Tendsto (fun i ↦ r i ^ ((k : ℝ) - s)) Filter.atTop (𝓝 0) := by
    simpa [Real.zero_rpow hks_pos.ne'] using hr_tendsto.rpow_const (Or.inr hks_pos.le)
  let I_good : Set ℕ := {i | N ≤ i ∧ r i ≤ 1 ∧ r i ^ ((k : ℝ) - s) ≤ ε_vol ∧
    R i < η_rad ∧ Metric.closedBall (x i) (3 * R i) ⊆ U}
  have hcov_ae : U ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop ⊆
      ⋃ i ∈ I_good, Metric.ball (x i) (R i) := by
    rintro y ⟨hyU, hylim⟩
    obtain ⟨δ, hδ, hball_y⟩ := Metric.isOpen_iff.mp hU_open y hyU
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp <|
      (Filter.eventually_ge_atTop N).and <|
      ((tendsto_order.mp hr_tendsto).2 1 zero_lt_one).and <|
      ((tendsto_order.mp hrks_tendsto).2 ε_vol hε).and <|
      (tendsto_order.mp hR_tendsto).2 (min η_rad (δ / 4)) (lt_min hη (by positivity))
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hylim
    obtain ⟨i, hi_ge, hyi⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hylim N₁)
    obtain ⟨hiN, hri1, hriks, hiR⟩ := hN₁ i hi_ge
    refine Set.mem_iUnion₂.mpr
      ⟨i, ⟨hiN, hri1.le, hriks.le, hiR.trans_le (min_le_left _ _), ?_⟩, hyi⟩
    intro z hz; apply hball_y; rw [Metric.mem_ball]
    have hzx : dist z (x i) ≤ 3 * R i := Metric.mem_closedBall.mp hz
    have hxy : dist (x i) y < R i := by rw [dist_comm]; exact Metric.mem_ball.mp hyi
    linarith [dist_triangle z (x i) y, hiR.trans_le (min_le_right η_rad (δ / 4))]
  have hlim_compl_null :
      (volume : Measure (Fin k → ℝ))
        (U \ Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop) = 0 := by
    let L := Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop
    have hL_meas : MeasurableSet L := by
      dsimp only [L]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ measurableSet_ball
    have hcompl0 : unitCubeLebesgue k Lᶜ = 0 := (prob_compl_eq_zero_iff hL_meas).mpr hfull
    rw [unitCubeLebesgue_def, Measure.restrict_apply hL_meas.compl] at hcompl0
    refine measure_mono_null ?_ hcompl0
    exact fun z hz ↦ ⟨hz.2, hball_sub (hU_sub hz.1)⟩
  have hvol_U_le : (volume : Measure (Fin k → ℝ)) U ≤
      (volume : Measure (Fin k → ℝ)) (⋃ i ∈ I_good, Metric.ball (x i) (R i)) := by
    have hsub : U ⊆ (U ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop) ∪
        (U \ Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop) := fun z hz ↦ by
      by_cases h : z ∈ Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    calc (volume : Measure (Fin k → ℝ)) U
        ≤ (volume : Measure (Fin k → ℝ))
            (U ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop) +
          (volume : Measure (Fin k → ℝ))
            (U \ Filter.limsup (fun i ↦ Metric.ball (x i) (R i)) Filter.atTop) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (volume : Measure (Fin k → ℝ)) (⋃ i ∈ I_good, Metric.ball (x i) (R i)) := by
          rw [hlim_compl_null, add_zero]; exact measure_mono hcov_ae
  let F_seq : ℕ → Finset ℕ := fun m ↦ (Finset.range m).filter (fun i ↦ i ∈ I_good)
  let A_seq : ℕ → Set (Fin k → ℝ) := fun m ↦ ⋃ i ∈ F_seq m, Metric.ball (x i) (R i)
  have hA_mono : Monotone A_seq := fun m₁ m₂ hle ↦
    Set.iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hle),
        (Finset.mem_filter.mp hi).2⟩, Subset.rfl⟩
  have hA_iUnion : (⋃ m : ℕ, A_seq m) = ⋃ i ∈ I_good, Metric.ball (x i) (R i) := by
    ext z
    simp only [Set.mem_iUnion, A_seq, F_seq, Finset.mem_filter, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, i, ⟨_, hi⟩, hzi⟩ ↦ ⟨i, hi, hzi⟩,
      fun ⟨i, hi, hzi⟩ ↦ ⟨i + 1, i, ⟨Nat.lt_succ_self i, hi⟩, hzi⟩⟩
  have hvol_ball_pos : 0 < (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ) := by
    rw [volume_ball_pi c hρ0]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hvol_U_pos : 0 < (volume : Measure (Fin k → ℝ)) U :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hvol_ball_pos.ne').trans_le hU_vol
  have hvol_U_ne_top : (volume : Measure (Fin k → ℝ)) U ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_ball_pi c hρ0]; exact ENNReal.ofReal_ne_top)
      (measure_mono hU_sub)
  have hhalf_lt : ENNReal.ofReal (1 / 2) * (volume : Measure (Fin k → ℝ)) U <
      (volume : Measure (Fin k → ℝ)) (⋃ m : ℕ, A_seq m) := by
    have hhalf1 : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    have hlt1 : ENNReal.ofReal (1 / 2) * (volume : Measure (Fin k → ℝ)) U <
        (volume : Measure (Fin k → ℝ)) U := by
      simpa [mul_comm] using ENNReal.mul_lt_mul_right hvol_U_pos.ne' hvol_U_ne_top hhalf1
    exact hlt1.trans_le (by rwa [hA_iUnion])
  obtain ⟨m, hm⟩ := ((tendsto_order.mp (MeasureTheory.tendsto_measure_iUnion_atTop hA_mono)).1 _
    hhalf_lt).exists
  let F : Finset ℕ := F_seq m
  have hF_good : ∀ i ∈ F, i ∈ I_good := fun i hi ↦ (Finset.mem_filter.mp hi).2
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (F : Set ℕ) x
      (fun i ↦ 3 * R i) (3 * η_rad)
      (fun i hi ↦ by linarith [(hF_good i hi).2.2.2.1]) 4 (by norm_num)
  let G : Finset ℕ := F.filter (fun i ↦ i ∈ u)
  have hG_eq : (G : Set ℕ) = u := by
    ext i; simp only [G, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu_sub h, h⟩⟩
  have hG_good : ∀ i ∈ G, i ∈ I_good := fun i hi ↦ hF_good i (Finset.mem_filter.mp hi).1
  have hG_disj : (G : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.closedBall (x i) (3 * R i)) := by
    rwa [hG_eq]
  have hAF_cov : A_seq m ⊆ ⋃ i ∈ G, Metric.closedBall (x i) (12 * R i) := by
    intro z hz; obtain ⟨a, haF, hza⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨b, hbu, hsub_ab⟩ := hu_cov a haF
    refine Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hu_sub hbu, hbu⟩, ?_⟩
    have h12 := hsub_ab (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [hR_pos a]) hza))
    rwa [show (4 : ℝ) * (3 * R b) = 12 * R b by ring] at h12
  have hvol_sum_ge : ENNReal.ofReal ((1 / 4 : ℝ) * (2 * ρ) ^ k) ≤
      ENNReal.ofReal ((24 : ℝ) ^ k * ∑ i ∈ G, r i ^ s) := by
    calc ENNReal.ofReal ((1 / 4 : ℝ) * (2 * ρ) ^ k)
        = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 2) *
            (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ)) := by
          rw [volume_ball_pi c hρ0, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 2) * (volume : Measure (Fin k → ℝ)) U := by gcongr
      _ ≤ (volume : Measure (Fin k → ℝ)) (A_seq m) := hm.le
      _ ≤ ∑ i ∈ G, (volume : Measure (Fin k → ℝ)) (Metric.closedBall (x i) (12 * R i)) :=
          (measure_mono hAF_cov).trans (measure_biUnion_finset_le G _)
      _ = ∑ i ∈ G, ENNReal.ofReal ((24 : ℝ) ^ k * r i ^ s) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [volume_closedBall_pi (x i) (by linarith [hR_pos i]),
              show 2 * (12 * R i) = 24 * R i by ring, mul_pow, hR_pow_k i]
      _ = ENNReal.ofReal ((24 : ℝ) ^ k * ∑ i ∈ G, r i ^ s) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (by positivity) (Real.rpow_nonneg (hr_pos i).le s), Finset.mul_sum]
  have hsum_ge : (1 / (4 * (12 : ℝ) ^ k)) * ρ ^ k ≤ ∑ i ∈ G, r i ^ s := by
    have hreal : (1 / 4 : ℝ) * (2 * ρ) ^ k ≤ (24 : ℝ) ^ k * ∑ i ∈ G, r i ^ s :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hr_pos i).le s))).mp hvol_sum_ge
    have h24 : (24 : ℝ) ^ k = (2 : ℝ) ^ k * (12 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [mul_pow, h24] at hreal
    rw [show (1 / (4 * (12 : ℝ) ^ k)) * ρ ^ k =
        ((1 / 4 : ℝ) * ((2 : ℝ) ^ k * ρ ^ k)) / ((2 : ℝ) ^ k * (12 : ℝ) ^ k) by field_simp]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hG_ne : G.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_ge
    linarith [show (0 : ℝ) < (1 / (4 * (12 : ℝ) ^ k)) * ρ ^ k by positivity]
  have hvol_shrunk : (volume : Measure (Fin k → ℝ)) (⋃ i ∈ G, Metric.closedBall (x i) (3 * r i)) ≤
      ENNReal.ofReal ε_vol * (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ) := by
    have hdisj_vol : ∑ i ∈ G, (volume : Measure (Fin k → ℝ)) (Metric.closedBall (x i) (3 * R i)) ≤
        (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ) := by
      rw [← measure_biUnion_finset hG_disj fun _ _ ↦ measurableSet_closedBall]
      exact measure_mono (Set.iUnion₂_subset fun i hi ↦ (hG_good i hi).2.2.2.2.trans hU_sub)
    calc (volume : Measure (Fin k → ℝ)) (⋃ i ∈ G, Metric.closedBall (x i) (3 * r i))
        ≤ ∑ i ∈ G, (volume : Measure (Fin k → ℝ)) (Metric.closedBall (x i) (3 * r i)) :=
          measure_biUnion_finset_le G _
      _ ≤ ∑ i ∈ G, ENNReal.ofReal ε_vol *
            (volume : Measure (Fin k → ℝ)) (Metric.closedBall (x i) (3 * R i)) :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [volume_closedBall_pi (x i) (by linarith [hr_pos i]),
              volume_closedBall_pi (x i) (by linarith [hR_pos i]), ← ENNReal.ofReal_mul hε.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hmul6 : (2 * (3 * r i)) ^ k = r i ^ ((k : ℝ) - s) * (2 * (3 * R i)) ^ k := by
              rw [show 2 * (3 * r i) = 6 * r i by ring, show 2 * (3 * R i) = 6 * R i by ring,
                mul_pow, mul_pow, hR_pow_k i, ← Real.rpow_natCast (r i) k]
              have hadd : r i ^ ((k : ℝ) - s) * r i ^ s = r i ^ (k : ℝ) := by
                rw [← Real.rpow_add (hr_pos i)]; congr 1; ring
              rw [← hadd]; ring
            rw [hmul6]
            exact mul_le_mul_of_nonneg_right (hG_good i hi).2.2.1
              (pow_nonneg (by linarith [hR_pos i]) k)
      _ = ENNReal.ofReal ε_vol *
            ∑ i ∈ G, (volume : Measure (Fin k → ℝ)) (Metric.closedBall (x i) (3 * R i)) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ε_vol * (volume : Measure (Fin k → ℝ)) (Metric.ball c ρ) := by gcongr
  exact ⟨G, hG_ne, fun i hi ↦
      ⟨(hG_good i hi).1, (hG_good i hi).2.1, (hG_good i hi).2.2.2.1, (hG_good i hi).2.2.2.2⟩,
    hG_disj, hsum_ge, hvol_shrunk⟩

private lemma mtp_exists_children_step {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 < s)
    (hsk : s < (k : ℝ)) {x : ℕ → (Fin k → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : unitCubeLebesgue k
      (Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ (s / (k : ℝ)))) Filter.atTop) = 1)
    (B : MtpBall k) (hB_pos : 0 < B.rad) (hB_le : B.rad ≤ 1 / 4)
    (hB_sub : Metric.closedBall B.center B.rad ⊆ Set.Icc (0 : Fin k → ℝ) 1)
    (hB_wt0 : 0 ≤ B.wt) (hB_wt_le : B.wt ≤ B.rad ^ s) (N : ℕ) :
    ∃ ch : Finset (MtpBall k), ch.Nonempty ∧
      (∀ L ∈ ch, 0 < L.rad ∧ L.rad ≤ B.rad / 2) ∧
      (∀ L ∈ ch, Metric.closedBall L.center L.rad ⊆ Metric.ball B.center B.rad) ∧
      (∀ L ∈ ch, 0 ≤ L.wt ∧ L.wt ≤ L.rad ^ s) ∧
      (∑ L ∈ ch, L.wt = B.wt) ∧
      ((ch : Set (MtpBall k)).PairwiseDisjoint fun L ↦ Metric.closedBall L.center L.rad) ∧
      (∀ L ∈ ch, ∃ i ≥ N, L.center = x i ∧ L.rad = r i) ∧
      (∀ (u : Fin k → ℝ) {δ : ℝ}, 0 < δ → ∀ S : Finset (MtpBall k), S ⊆ ch → 2 ≤ S.card →
        (∀ L ∈ S, (Metric.closedBall L.center L.rad ∩ Metric.ball u δ).Nonempty) →
        ∑ L ∈ S, L.wt ≤ mtpConst k s * δ ^ s) := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let R : ℕ → ℝ := fun i ↦ r i ^ (s / (k : ℝ))
  have hR_pos : ∀ i, 0 < R i := fun i ↦ Real.rpow_pos_of_pos (hr_pos i) _
  have hR_pow_k : ∀ i, R i ^ k = r i ^ s := fun i ↦ by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_pos i).le, div_mul_cancel₀ s hkR.ne']
  have hr_le_R : ∀ i, r i ≤ 1 → r i ≤ R i := fun i hi1 ↦ by
    calc r i = r i ^ (1 : ℝ) := (Real.rpow_one (r i)).symm
      _ ≤ R i := Real.rpow_le_rpow_of_exponent_ge (hr_pos i) hi1 ((div_le_one hkR).mpr hsk.le)
  let c₁ : ℝ := 1 / (4 * (12 : ℝ) ^ k)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  let M : ℕ := Nat.ceil (B.rad ^ (s - (k : ℝ)) / c₁)
  have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hB_pos _) hc₁_pos)
  have hM_ge : B.rad ^ (s - (k : ℝ)) / c₁ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ (4 * (12 : ℝ) ^ k + 1) * B.rad ^ (s - (k : ℝ)) := by
    have hpow_ge1 : 1 ≤ B.rad ^ (s - (k : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hB_pos (hB_le.trans (by norm_num))
        (sub_nonpos.mpr hsk.le)
    have hlt := Nat.ceil_lt_add_one
      (div_nonneg (Real.rpow_nonneg hB_pos.le (s - (k : ℝ))) hc₁_pos.le)
    have hdiv : B.rad ^ (s - (k : ℝ)) / c₁ = (4 * (12 : ℝ) ^ k) * B.rad ^ (s - (k : ℝ)) := by
      dsimp only [c₁]; field_simp
    nlinarith
  have hrounds : ∀ t : ℕ, ∃ G : Fin t → Finset ℕ,
      (∀ j : Fin t, (G j).Nonempty) ∧
      (∀ j : Fin t, ∀ i ∈ G j, N ≤ i ∧ r i ≤ 1 ∧ R i < B.rad / 24 ∧
        Metric.closedBall (x i) (3 * R i) ⊆ Metric.ball B.center B.rad) ∧
      (∀ j : Fin t, ((G j : Set ℕ).PairwiseDisjoint fun i ↦ Metric.closedBall (x i) (3 * R i))) ∧
      (∀ j₁ j₂ : Fin t, j₁ < j₂ → ∀ i₁ ∈ G j₁, ∀ i₂ ∈ G j₂,
        Disjoint (Metric.closedBall (x i₂) (3 * R i₂)) (Metric.closedBall (x i₁) (3 * r i₁)) ∧
        R i₂ < (1 / 2 : ℝ) * r i₁) ∧
      (∀ j : Fin t, c₁ * B.rad ^ k ≤ ∑ i ∈ G j, r i ^ s) ∧
      (∀ j : Fin t,
        (volume : Measure (Fin k → ℝ)) (⋃ i ∈ G j, Metric.closedBall (x i) (3 * r i)) ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ((j : ℕ) + 2)) *
            (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad)) := by
    intro t; induction t with
    | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
        fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ m ih =>
      obtain ⟨G, hG_ne, hG_prop, hG_disj, hG_cross, hG_sum, hG_vol⟩ := ih
      let Prev : Set (Fin k → ℝ) := ⋃ j : Fin m, ⋃ i ∈ G j, Metric.closedBall (x i) (3 * r i)
      have hPrev_closed : IsClosed Prev := isClosed_iUnion_of_finite fun j ↦
        (G j).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
      let U : Set (Fin k → ℝ) := Metric.ball B.center B.rad \ Prev
      have hPrev_vol : (volume : Measure (Fin k → ℝ)) Prev ≤
          ENNReal.ofReal (1 / 2) * (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) := by
        have hgeom : ∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 2) ≤ 1 / 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℝ)⁻¹ ^ (j + 2))]
          have hfac : ∀ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 2) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ j := fun j ↦ by
            rw [pow_add]; norm_num; ring
          simp_rw [hfac, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          have heq : (1 / 4 : ℝ) * (((2 : ℝ)⁻¹ ^ m - 1) / ((2 : ℝ)⁻¹ - 1)) =
              (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ m) := by ring
          rw [heq]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m by positivity]
        calc (volume : Measure (Fin k → ℝ)) Prev
            ≤ ∑ j : Fin m, (volume : Measure (Fin k → ℝ))
                (⋃ i ∈ G j, Metric.closedBall (x i) (3 * r i)) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ j : Fin m, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ ((j : ℕ) + 2)) *
                (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) :=
              Finset.sum_le_sum fun j _ ↦ hG_vol j
          _ = ENNReal.ofReal (∑ j : Fin m, (2 : ℝ)⁻¹ ^ ((j : ℕ) + 2)) *
                (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) := by
              rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          _ ≤ ENNReal.ofReal (1 / 2) *
                (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) := by gcongr
      have hU_vol : ENNReal.ofReal (1 / 2) *
          (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) ≤
          (volume : Measure (Fin k → ℝ)) U := by
        have hball_le : (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) ≤
            (volume : Measure (Fin k → ℝ)) U + (volume : Measure (Fin k → ℝ)) Prev :=
          (measure_mono fun z hz ↦ (em (z ∈ Prev)).elim Or.inr fun hp ↦ Or.inl ⟨hz, hp⟩).trans
            (measure_union_le U Prev)
        have hsplit : ENNReal.ofReal (1 / 2) *
            (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) +
            ENNReal.ofReal (1 / 2) *
              (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) =
            (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
        have hfin : ENNReal.ofReal (1 / 2) *
            (volume : Measure (Fin k → ℝ)) (Metric.ball B.center B.rad) ≠ ⊤ := by
          rw [volume_ball_pi B.center hB_pos]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        exact (ENNReal.add_le_add_iff_right hfin).mp
          (by rw [hsplit]; exact hball_le.trans (add_le_add_right hPrev_vol _))
      let prevIdx : Finset ℕ := Finset.univ.biUnion G
      let η_rad : ℝ := if hne : prevIdx.Nonempty then
          min (B.rad / 24) ((1 / 2 : ℝ) * prevIdx.inf' hne r) else B.rad / 24
      have hη_pos : 0 < η_rad := by
        dsimp only [η_rad]; split_ifs with hne
        · exact lt_min (by positivity) (mul_pos (by norm_num)
            ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hr_pos i))
        · positivity
      have hη_le_rad : η_rad ≤ B.rad / 24 := by
        dsimp only [η_rad]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      obtain ⟨G_new, hGnew_ne, hGnew_prop, hGnew_disj, hGnew_sum, hGnew_vol⟩ :=
        mtp_extract_round hk hs0 hsk hr_pos hr_tendsto hfull hB_pos
          (Metric.ball_subset_closedBall.trans hB_sub) (Metric.isOpen_ball.sdiff hPrev_closed)
          Set.sdiff_subset hU_vol N hη_pos (by positivity : 0 < (2 : ℝ)⁻¹ ^ (m + 2))
      refine ⟨Fin.snoc G G_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [Fin.snoc_last] using hGnew_ne
        · simpa [Fin.snoc_castSucc] using hG_ne j'
      · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last]; intro i hi
          obtain ⟨hiN, hri1, hiR, hiU⟩ := hGnew_prop i hi
          exact ⟨hiN, hri1, hiR.trans_le hη_le_rad, hiU.trans Set.sdiff_subset⟩
        · simpa [Fin.snoc_castSucc] using hG_prop j'
      · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [Fin.snoc_last] using hGnew_disj
        · simpa [Fin.snoc_castSucc] using hG_disj j'
      · intro j₁ j₂
        refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
        · refine Fin.lastCases (fun hlt ↦ absurd hlt (lt_irrefl _)) (fun j₁' _ ↦ ?_) j₁
          simp only [Fin.snoc_castSucc, Fin.snoc_last]; intro i₁ hi₁ i₂ hi₂
          obtain ⟨_, _, hi₂R, hi₂U⟩ := hGnew_prop i₂ hi₂
          refine ⟨Set.disjoint_left.mpr fun z hz₂ hz₁ ↦ (hi₂U hz₂).2
            (Set.mem_iUnion.mpr ⟨j₁', Set.mem_iUnion₂.mpr ⟨i₁, hi₁, hz₁⟩⟩), ?_⟩
          have hi₁_prev : i₁ ∈ prevIdx := Finset.mem_biUnion.mpr ⟨j₁', Finset.mem_univ _, hi₁⟩
          have hη_le_half : η_rad ≤ (1 / 2 : ℝ) * r i₁ := by
            have hne : prevIdx.Nonempty := ⟨i₁, hi₁_prev⟩
            dsimp only [η_rad]; simp only [hne, ↓reduceDIte]
            exact (min_le_right _ _).trans
              (mul_le_mul_of_nonneg_left (Finset.inf'_le r hi₁_prev) (by norm_num))
          exact hi₂R.trans_le hη_le_half
        · refine Fin.lastCases (fun hlt ↦ absurd hlt (not_lt.mpr (Fin.le_last _)))
            (fun j₁' hlt ↦ ?_) j₁
          simp only [Fin.snoc_castSucc]
          exact hG_cross j₁' j₂' (Fin.castSucc_lt_castSucc_iff.mp hlt)
      · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [Fin.snoc_last, c₁] using hGnew_sum
        · simpa [Fin.snoc_castSucc] using hG_sum j'
      · intro j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [Fin.snoc_last] using hGnew_vol
        · simpa [Fin.snoc_castSucc] using hG_vol j'
  obtain ⟨G, hG_ne, hG_prop, hG_disj, hG_cross, hG_sum, _⟩ := hrounds M
  have hG_pair_disj : (Set.univ : Set (Fin M)).PairwiseDisjoint (fun j ↦ (G j : Set ℕ)) := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro i hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp (hG_cross j₁ j₂ hlt i hi₁ i hi₂).1
        (Metric.mem_closedBall_self (by linarith [hR_pos i]))
        (Metric.mem_closedBall_self (by linarith [hr_pos i]))
    · exact Set.disjoint_left.mp (hG_cross j₂ j₁ hgt i hi₂ i hi₁).1
        (Metric.mem_closedBall_self (by linarith [hR_pos i]))
        (Metric.mem_closedBall_self (by linarith [hr_pos i]))
  let K_idx : Finset ℕ := Finset.univ.biUnion G
  have hK_idx_disj3r :
      (K_idx : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.closedBall (x i) (3 * r i)) := by
    intro i₁ hi₁ i₂ hi₂ hne
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_biUnion.mp hi₁
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.mp hi₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact ((hG_cross j₁ j₂ hlt i₁ hj₁ i₂ hj₂).1.mono_left
        (Metric.closedBall_subset_closedBall
          (by linarith [hr_le_R i₂ (hG_prop j₂ i₂ hj₂).2.1]))).symm
    · exact (hG_disj j₁ hj₁ hj₂ hne).mono
        (Metric.closedBall_subset_closedBall (by linarith [hr_le_R i₁ (hG_prop j₁ i₁ hj₁).2.1]))
        (Metric.closedBall_subset_closedBall (by linarith [hr_le_R i₂ (hG_prop j₁ i₂ hj₂).2.1]))
    · exact (hG_cross j₂ j₁ hgt i₂ hj₂ i₁ hj₁).1.mono_left
        (Metric.closedBall_subset_closedBall (by linarith [hr_le_R i₁ (hG_prop j₁ i₁ hj₁).2.1]))
  let S_B : ℝ := ∑ i ∈ K_idx, r i ^ s
  have hS_ge : B.rad ^ s ≤ S_B := by
    have hK_sum : S_B = ∑ j : Fin M, ∑ i ∈ G j, r i ^ s :=
      Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦
        Finset.disjoint_coe.mp (hG_pair_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
    calc B.rad ^ s = (B.rad ^ (s - (k : ℝ)) / c₁) * (c₁ * B.rad ^ k) := by
          rw [← Real.rpow_natCast B.rad k]
          have hadd : B.rad ^ (s - (k : ℝ)) * B.rad ^ (k : ℝ) = B.rad ^ s := by
            rw [← Real.rpow_add hB_pos]; congr 1; ring
          field_simp [hc₁_pos.ne']; linarith
      _ ≤ (M : ℝ) * (c₁ * B.rad ^ k) := by gcongr
      _ = ∑ _j : Fin M, c₁ * B.rad ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin M, ∑ i ∈ G j, r i ^ s := Finset.sum_le_sum fun j _ ↦ hG_sum j
      _ = S_B := hK_sum.symm
  have hS_pos : 0 < S_B := (Real.rpow_pos_of_pos hB_pos s).trans_le hS_ge
  let mkBall : ℕ → MtpBall k := fun i ↦ ⟨x i, r i, (r i ^ s / S_B) * B.wt⟩
  have hmk_inj : Set.InjOn mkBall (K_idx : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    by_contra hne
    have hx_eq : x i₁ = x i₂ := congrArg MtpBall.center heq
    exact Set.disjoint_left.mp (hK_idx_disj3r hi₁ hi₂ hne)
      (Metric.mem_closedBall_self (by linarith [hr_pos i₁]))
      (hx_eq ▸ Metric.mem_closedBall_self (by linarith [hr_pos i₂]))
  have hwt_le_r : ∀ i : ℕ, (r i ^ s / S_B) * B.wt ≤ r i ^ s := fun i ↦ by
    have hrs : 0 ≤ r i ^ s := Real.rpow_nonneg (hr_pos i).le s
    calc (r i ^ s / S_B) * B.wt ≤ (r i ^ s / B.rad ^ s) * B.rad ^ s :=
          mul_le_mul (div_le_div_of_nonneg_left hrs (Real.rpow_pos_of_pos hB_pos s) hS_ge)
            hB_wt_le hB_wt0 (div_nonneg hrs (Real.rpow_pos_of_pos hB_pos s).le)
      _ = r i ^ s := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hB_pos s).ne'
  let ch : Finset (MtpBall k) := K_idx.image mkBall
  refine ⟨ch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hG_ne ⟨0, hM_pos⟩
    exact ⟨mkBall i₀, Finset.mem_image_of_mem mkBall
      (Finset.mem_biUnion.mpr ⟨⟨0, hM_pos⟩, Finset.mem_univ _, hi₀⟩)⟩
  · intro L hL; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
    exact ⟨hr_pos i, by linarith [hr_le_R i (hG_prop j i hij).2.1, (hG_prop j i hij).2.2.1]⟩
  · intro L hL; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
    exact (Metric.closedBall_subset_closedBall
      (by linarith [hr_pos i, hr_le_R i (hG_prop j i hij).2.1])).trans (hG_prop j i hij).2.2.2
  · intro L hL; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨mul_nonneg (div_nonneg (Real.rpow_nonneg (hr_pos i).le s) hS_pos.le) hB_wt0, hwt_le_r i⟩
  · rw [Finset.sum_image hmk_inj]; dsimp only [mkBall]
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hS_pos.ne', one_mul]
  · intro L₁ hL₁ L₂ hL₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hL₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hL₂
    exact (hK_idx_disj3r hi₁ hi₂ (fun h ↦ hne (congrArg mkBall h))).mono
      (Metric.closedBall_subset_closedBall (by linarith [hr_pos i₁]))
      (Metric.closedBall_subset_closedBall (by linarith [hr_pos i₂]))
  · intro L hL; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
    exact ⟨i, (hG_prop j i hij).1, rfl, rfl⟩
  · intro u δ hδ S hS_sub hS_card hS_hit
    by_cases hδ_ge : B.rad ≤ δ
    · calc ∑ L ∈ S, L.wt ≤ ∑ L ∈ ch, L.wt :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun L hL _ ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
              exact mul_nonneg (div_nonneg (Real.rpow_nonneg (hr_pos i).le s) hS_pos.le) hB_wt0
        _ = B.wt := by
            rw [Finset.sum_image hmk_inj]; dsimp only [mkBall]
            rw [← Finset.sum_mul, ← Finset.sum_div, div_self hS_pos.ne', one_mul]
        _ ≤ B.rad ^ s := hB_wt_le
        _ ≤ δ ^ s := Real.rpow_le_rpow hB_pos.le hδ_ge hs0.le
        _ ≤ mtpConst k s * δ ^ s :=
            le_mul_of_one_le_left (Real.rpow_nonneg hδ.le s) (one_le_mtpConst k hs0)
    · push Not at hδ_ge
      let idx_hit : Finset ℕ := K_idx.filter fun i ↦ mkBall i ∈ S
      have hS_eq : S = idx_hit.image mkBall := by
        ext L; simp only [idx_hit, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun hL ↦ ?_, fun ⟨i, ⟨_, hi⟩, heq⟩ ↦ heq ▸ hi⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS_sub hL); exact ⟨i, ⟨hi, hL⟩, rfl⟩
      have hidx_card : 2 ≤ idx_hit.card := by
        rwa [hS_eq, Finset.card_image_of_injOn
          (hmk_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))] at hS_card
      have hidx_hit : ∀ i ∈ idx_hit, (Metric.closedBall (x i) (r i) ∩ Metric.ball u δ).Nonempty :=
        fun i hi ↦ hS_hit (mkBall i) (Finset.mem_filter.mp hi).2
      have hsum_hit_le : ∑ L ∈ S, L.wt ≤ ∑ i ∈ idx_hit, r i ^ s := by
        rw [hS_eq, Finset.sum_image
          (hmk_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
        exact Finset.sum_le_sum fun i _ ↦ hwt_le_r i
      let S_small : Finset ℕ := idx_hit.filter fun i ↦ R i ≤ δ
      let S_large : Finset ℕ := idx_hit.filter fun i ↦ ¬(R i ≤ δ)
      have hsplit : ∑ i ∈ idx_hit, r i ^ s =
          (∑ i ∈ S_small, r i ^ s) + (∑ i ∈ S_large, r i ^ s) :=
        (Finset.sum_filter_add_sum_filter_not idx_hit (fun i ↦ R i ≤ δ) (fun i ↦ r i ^ s)).symm
      have hsmall_le : ∑ i ∈ S_small, r i ^ s ≤
          (4 * (12 : ℝ) ^ k + 1) * (5 / 3 : ℝ) ^ k * δ ^ s := by
        have hround_le : ∀ j : Fin M,
            ∑ i ∈ S_small ∩ G j, r i ^ s ≤ (5 / 3 : ℝ) ^ k * δ ^ k := fun j ↦ by
          have hsub_ball : ∀ i ∈ S_small ∩ G j,
              Metric.closedBall (x i) (3 * R i) ⊆ Metric.ball u (5 * δ) := fun i hi ↦ by
            have hi_s := (Finset.mem_inter.mp hi).1
            have hi_Rle : R i ≤ δ := (Finset.mem_filter.mp hi_s).2
            have hi_rR := hr_le_R i (hG_prop j i (Finset.mem_inter.mp hi).2).2.1
            obtain ⟨p, hpi, hpu⟩ := hidx_hit i (Finset.mem_filter.mp hi_s).1
            intro z hz; rw [Metric.mem_ball]
            have h1 : dist z (x i) ≤ 3 * R i := Metric.mem_closedBall.mp hz
            have h2 : dist (x i) p ≤ r i := by rw [dist_comm]; exact Metric.mem_closedBall.mp hpi
            have h3 : dist p u < δ := Metric.mem_ball.mp hpu
            linarith [dist_triangle z (x i) p, dist_triangle z p u]
          have hdisj_inter : ((S_small ∩ G j : Finset ℕ) : Set ℕ).PairwiseDisjoint
              (fun i ↦ Metric.closedBall (x i) (3 * R i)) :=
            (hG_disj j).subset (Finset.coe_subset.mpr Finset.inter_subset_right)
          have hvol_le : ENNReal.ofReal ((6 : ℝ) ^ k * ∑ i ∈ S_small ∩ G j, r i ^ s) ≤
              ENNReal.ofReal ((10 * δ) ^ k) := by
            calc ENNReal.ofReal ((6 : ℝ) ^ k * ∑ i ∈ S_small ∩ G j, r i ^ s)
                = ∑ i ∈ S_small ∩ G j, ENNReal.ofReal ((6 : ℝ) ^ k * r i ^ s) := by
                  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
                    mul_nonneg (by positivity) (Real.rpow_nonneg (hr_pos i).le s)]
              _ = ∑ i ∈ S_small ∩ G j,
                    (volume : Measure (Fin k → ℝ)) (Metric.closedBall (x i) (3 * R i)) :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [volume_closedBall_pi (x i) (by linarith [hR_pos i]),
                      show 2 * (3 * R i) = 6 * R i by ring, mul_pow, hR_pow_k i]
              _ = (volume : Measure (Fin k → ℝ))
                    (⋃ i ∈ S_small ∩ G j, Metric.closedBall (x i) (3 * R i)) :=
                  (measure_biUnion_finset hdisj_inter fun _ _ ↦ measurableSet_closedBall).symm
              _ ≤ (volume : Measure (Fin k → ℝ)) (Metric.ball u (5 * δ)) :=
                  measure_mono (Set.iUnion₂_subset hsub_ball)
              _ = ENNReal.ofReal ((10 * δ) ^ k) := by
                  rw [volume_ball_pi u (by positivity)]; ring_nf
          have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
          have h10 : (10 * δ) ^ k = (6 : ℝ) ^ k * ((5 / 3 : ℝ) ^ k * δ ^ k) := by
            rw [← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
          exact le_of_mul_le_mul_left (h10 ▸ hreal) (by positivity)
        have hSsmall_sub : S_small ⊆ Finset.univ.biUnion (fun j : Fin M ↦ S_small ∩ G j) :=
          fun i hi ↦ by
            obtain ⟨j, _, hj⟩ :=
              Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hi, hj⟩⟩
        have hsum_M : ∑ i ∈ S_small, r i ^ s ≤ (M : ℝ) * ((5 / 3 : ℝ) ^ k * δ ^ k) := by
          calc ∑ i ∈ S_small, r i ^ s
              ≤ ∑ i ∈ Finset.univ.biUnion (fun j : Fin M ↦ S_small ∩ G j), r i ^ s :=
                Finset.sum_le_sum_of_subset_of_nonneg hSsmall_sub
                  fun i _ _ ↦ Real.rpow_nonneg (hr_pos i).le s
            _ ≤ ∑ j : Fin M, ∑ i ∈ S_small ∩ G j, r i ^ s :=
                sum_biUnion_le_sum Finset.univ (fun j : Fin M ↦ S_small ∩ G j)
                  (fun i ↦ Real.rpow_nonneg (hr_pos i).le s)
            _ ≤ ∑ _j : Fin M, ((5 / 3 : ℝ) ^ k * δ ^ k) := Finset.sum_le_sum fun j _ ↦ hround_le j
            _ = (M : ℝ) * ((5 / 3 : ℝ) ^ k * δ ^ k) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hpow_comp : B.rad ^ (s - (k : ℝ)) * δ ^ k ≤ δ ^ s := by
          have h1 : B.rad ^ (s - (k : ℝ)) * δ ^ k = (δ / B.rad) ^ ((k : ℝ) - s) * δ ^ s := by
            rw [Real.div_rpow hδ.le hB_pos.le, ← Real.rpow_natCast δ k, div_eq_mul_inv]
            have hnum : δ ^ ((k : ℝ) - s) * δ ^ s = δ ^ (k : ℝ) := by
              rw [← Real.rpow_add hδ]; congr 1; ring
            have hden : (B.rad ^ ((k : ℝ) - s))⁻¹ = B.rad ^ (s - (k : ℝ)) := by
              rw [← Real.rpow_neg hB_pos.le]; congr 1; ring
            rw [hden, ← hnum]; ring
          rw [h1]
          have hle1 : (δ / B.rad) ^ ((k : ℝ) - s) ≤ 1 :=
            Real.rpow_le_one (by positivity)
              ((div_le_one hB_pos).mpr hδ_ge.le) (sub_nonneg.mpr hsk.le)
          exact (mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hδ.le s)).trans_eq (one_mul _)
        calc ∑ i ∈ S_small, r i ^ s ≤ (M : ℝ) * ((5 / 3 : ℝ) ^ k * δ ^ k) := hsum_M
          _ ≤ ((4 * (12 : ℝ) ^ k + 1) * B.rad ^ (s - (k : ℝ))) * ((5 / 3 : ℝ) ^ k * δ ^ k) := by
              gcongr
          _ = (4 * (12 : ℝ) ^ k + 1) * (5 / 3 : ℝ) ^ k * (B.rad ^ (s - (k : ℝ)) * δ ^ k) := by ring
          _ ≤ (4 * (12 : ℝ) ^ k + 1) * (5 / 3 : ℝ) ^ k * δ ^ s := by gcongr
      have hlarge_le : ∑ i ∈ S_large, r i ^ s ≤ δ ^ s / (1 - (1 / 2 : ℝ) ^ s) := by
        let rd : ℕ → ℕ := fun i ↦ if h : ∃ j : Fin M, i ∈ G j then (Classical.choose h).val else 0
        have hrd_mem : ∀ i ∈ K_idx, ∃ j : Fin M, i ∈ G j ∧ rd i = j.val := fun i hi ↦ by
          have hex : ∃ j : Fin M, i ∈ G j := by
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi; exact ⟨j, hj⟩
          refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
          dsimp only [rd]; simp only [hex, ↓reduceDIte]
        have hr_le_δ : ∀ i ∈ S_large, r i ≤ δ := fun i hi ↦ by
          have hi_hit := (Finset.mem_filter.mp hi).1
          have hi_K := (Finset.mem_filter.mp hi_hit).1
          obtain ⟨j, hj_hit, hj_ne⟩ : ∃ j ∈ idx_hit, j ≠ i := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < idx_hit.card)
            by_cases hai : a = i
            · exact ⟨b, hb, fun h ↦ hab (hai.trans h.symm)⟩
            · exact ⟨a, ha, hai⟩
          obtain ⟨p₁, hp₁i, hp₁u⟩ := hidx_hit i hi_hit
          obtain ⟨p₂, hp₂j, hp₂u⟩ := hidx_hit j hj_hit
          have hdist_gt : 3 * r i + 3 * r j < dist (x i) (x j) :=
            add_lt_dist_of_disjoint_closedBall (by linarith [hr_pos i]) (by linarith [hr_pos j])
              (hK_idx_disj3r hi_K (Finset.mem_filter.mp hj_hit).1 hj_ne.symm)
          have h1 : dist (x i) p₁ ≤ r i := by rw [dist_comm]; exact Metric.mem_closedBall.mp hp₁i
          have h2 : dist p₁ u < δ := Metric.mem_ball.mp hp₁u
          have h3 : dist u p₂ < δ := by rw [dist_comm]; exact Metric.mem_ball.mp hp₂u
          have h4 : dist p₂ (x j) ≤ r j := Metric.mem_closedBall.mp hp₂j
          linarith [dist_triangle (x i) p₁ u, dist_triangle (x i) u p₂,
            dist_triangle (x i) p₂ (x j), hr_pos j]
        have hrd_inj : ∀ i₁ ∈ S_large, ∀ i₂ ∈ S_large, i₁ ≠ i₂ → rd i₁ ≠ rd i₂ :=
          fun i₁ hi₁ i₂ hi₂ hne heq ↦ by
          have hi₁_hit := (Finset.mem_filter.mp hi₁).1
          have hi₂_hit := (Finset.mem_filter.mp hi₂).1
          have hR₁ : δ < R i₁ := not_le.mp (Finset.mem_filter.mp hi₁).2
          obtain ⟨j₁, hj₁, hrd₁⟩ := hrd_mem i₁ (Finset.mem_filter.mp hi₁_hit).1
          obtain ⟨j₂, hj₂, hrd₂⟩ := hrd_mem i₂ (Finset.mem_filter.mp hi₂_hit).1
          have hj_eq : j₁ = j₂ := Fin.ext (by omega)
          subst hj_eq
          obtain ⟨p₁, hp₁i, hp₁u⟩ := hidx_hit i₁ hi₁_hit
          obtain ⟨p₂, hp₂i, hp₂u⟩ := hidx_hit i₂ hi₂_hit
          have hdist_gt : 3 * R i₁ + 3 * R i₂ < dist (x i₁) (x i₂) :=
            add_lt_dist_of_disjoint_closedBall (by linarith [hR_pos i₁]) (by linarith [hR_pos i₂])
              (hG_disj j₁ hj₁ hj₂ hne)
          have h1 : dist (x i₁) p₁ ≤ R i₁ :=
            (by rw [dist_comm]; exact Metric.mem_closedBall.mp hp₁i : dist (x i₁) p₁ ≤ r i₁).trans
              (hr_le_R i₁ (hG_prop j₁ i₁ hj₁).2.1)
          have h2 : dist p₁ u < δ := Metric.mem_ball.mp hp₁u
          have h3 : dist u p₂ < δ := by rw [dist_comm]; exact Metric.mem_ball.mp hp₂u
          have h4 : dist p₂ (x i₂) ≤ R i₂ :=
            (Metric.mem_closedBall.mp hp₂i).trans (hr_le_R i₂ (hG_prop j₁ i₂ hj₂).2.1)
          linarith [dist_triangle (x i₁) p₁ u, dist_triangle (x i₁) u p₂,
            dist_triangle (x i₁) p₂ (x i₂), hR_pos i₂]
        have hhalf : ∀ i₁ ∈ S_large, ∀ i₂ ∈ S_large, rd i₁ < rd i₂ →
            r i₂ ≤ (1 / 2 : ℝ) * r i₁ := fun i₁ hi₁ i₂ hi₂ hlt ↦ by
          obtain ⟨j₁, hj₁, hrd₁⟩ := hrd_mem i₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).1
          obtain ⟨j₂, hj₂, hrd₂⟩ := hrd_mem i₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).1
          exact (hr_le_R i₂ (hG_prop j₂ i₂ hj₂).2.1).trans
            (hG_cross j₁ j₂ (Fin.lt_def.mpr (by omega)) i₁ hj₁ i₂ hj₂).2.le
        exact sum_rpow_le_of_halving hs0 r rd S_large.card S_large rfl hδ
          (fun i hi ↦ ⟨hr_pos i, hr_le_δ i hi⟩) hrd_inj hhalf
      calc ∑ L ∈ S, L.wt ≤ (∑ i ∈ S_small, r i ^ s) + (∑ i ∈ S_large, r i ^ s) :=
            hsum_hit_le.trans_eq hsplit
        _ ≤ (4 * (12 : ℝ) ^ k + 1) * (5 / 3 : ℝ) ^ k * δ ^ s +
              δ ^ s / (1 - (1 / 2 : ℝ) ^ s) := add_le_add hsmall_le hlarge_le
        _ = mtpConst k s * δ ^ s := by dsimp only [mtpConst]; ring

/-- **Beresnevich–Velani Mass Transference Principle (`dimH` form)**: for $k \ge 1$,
$0 < s < k$, and balls $B(\mathbf{x}_i, r_i)$ in $\mathbb{R}^k$ with $r_i > 0$ and $r_i \to 0$,
if $\lambda_k(\limsup_i B(\mathbf{x}_i, r_i^{s/k})) = 1$, then
$\dim_{\mathrm{H}}([0, 1)^k \cap \limsup_i \overline{B}(\mathbf{x}_i, r_i)) \ge s$. -/
theorem mass_transference_principle_dimH {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 < s)
    (hsk : s < (k : ℝ)) {x : ℕ → (Fin k → ℝ)} {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i)
    (hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : unitCubeLebesgue k
      (Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ (s / (k : ℝ)))) Filter.atTop) = 1) :
    ENNReal.ofReal s ≤
      dimH (unitHalfOpenCube k ∩
        Filter.limsup (fun i ↦ Metric.closedBall (x i) (r i)) Filter.atTop) := by
  classical
  let B₀ : MtpBall k := ⟨fun _ ↦ 1 / 2, 1 / 4, (1 / 4 : ℝ) ^ s⟩
  have hB₀_half : Metric.closedBall B₀.center B₀.rad ⊆ unitHalfOpenCube k := by
    intro z hz
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hz
    rw [mem_unitHalfOpenCube]; intro j
    have h := abs_sub_le_iff.mp (by simpa [Real.dist_eq, B₀] using hz j)
    constructor <;> linarith [h.1, h.2]
  have hB₀_sub : Metric.closedBall B₀.center B₀.rad ⊆ Set.Icc (0 : Fin k → ℝ) 1 :=
    hB₀_half.trans (by rw [← unitClosedCube_def]; exact unitHalfOpenCube_subset_unitClosedCube k)
  let GoodLevel (n : ℕ) (K : Finset (MtpBall k)) : Prop :=
    K.Nonempty ∧
    (∀ B ∈ K, 0 < B.rad ∧ B.rad ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) ∧
    (∀ B ∈ K, Metric.closedBall B.center B.rad ⊆ Metric.closedBall B₀.center B₀.rad) ∧
    (∀ B ∈ K, 0 ≤ B.wt ∧ B.wt ≤ B.rad ^ s) ∧
    (∑ B ∈ K, B.wt = (1 / 4 : ℝ) ^ s) ∧
    ((K : Set (MtpBall k)).PairwiseDisjoint fun B ↦ Metric.closedBall B.center B.rad) ∧
    (1 ≤ n → ∀ B ∈ K, ∃ i ≥ n, B.center = x i ∧ B.rad = r i)
  let ChildOk (n : ℕ) (B : MtpBall k) (C : Finset (MtpBall k)) : Prop :=
    C.Nonempty ∧
    (∀ L ∈ C, 0 < L.rad ∧ L.rad ≤ B.rad / 2) ∧
    (∀ L ∈ C, Metric.closedBall L.center L.rad ⊆ Metric.ball B.center B.rad) ∧
    (∀ L ∈ C, 0 ≤ L.wt ∧ L.wt ≤ L.rad ^ s) ∧
    (∑ L ∈ C, L.wt = B.wt) ∧
    ((C : Set (MtpBall k)).PairwiseDisjoint fun L ↦ Metric.closedBall L.center L.rad) ∧
    (∀ L ∈ C, ∃ i ≥ n + 1, L.center = x i ∧ L.rad = r i) ∧
    (∀ (u : Fin k → ℝ) {δ : ℝ}, 0 < δ → ∀ S : Finset (MtpBall k), S ⊆ C → 2 ≤ S.card →
      (∀ L ∈ S, (Metric.closedBall L.center L.rad ∩ Metric.ball u δ).Nonempty) →
      ∑ L ∈ S, L.wt ≤ mtpConst k s * δ ^ s)
  have hex_step : ∀ n (K : Finset (MtpBall k)), GoodLevel n K →
      ∃ K' ch, GoodLevel (n + 1) K' ∧ K' = K.biUnion ch ∧ ∀ B ∈ K, ChildOk n B (ch B) := by
    intro n K ⟨hKne, hKrad, hKsub, hKwt, hKsum, hKdisj, _⟩
    have hch_ex : ∀ B ∈ K, ∃ C, ChildOk n B C := fun B hB ↦
      mtp_exists_children_step hk hs0 hsk hr_pos hr_tendsto hfull B (hKrad B hB).1
        ((hKrad B hB).2.trans (by
          have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith))
        ((hKsub B hB).trans hB₀_sub) (hKwt B hB).1 (hKwt B hB).2 (n + 1)
    let ch : MtpBall k → Finset (MtpBall k) := fun B ↦
      if hB : B ∈ K then Classical.choose (hch_ex B hB) else ∅
    have hch_spec : ∀ B ∈ K, ChildOk n B (ch B) := fun B hB ↦ by
      dsimp only [ch]; simp only [hB, ↓reduceDIte]; exact Classical.choose_spec (hch_ex B hB)
    have hch_disj : (K : Set (MtpBall k)).PairwiseDisjoint (fun B ↦ (ch B : Set (MtpBall k))) := by
      intro B₁ hB₁ B₂ hB₂ hne; rw [Function.onFun, Set.disjoint_left]; intro L hL₁ hL₂
      have hpos := ((hch_spec B₁ hB₁).2.1 L hL₁).1
      exact Set.disjoint_left.mp (hKdisj hB₁ hB₂ hne)
        (Metric.ball_subset_closedBall ((hch_spec B₁ hB₁).2.2.1 L hL₁
          (Metric.mem_closedBall_self hpos.le)))
        (Metric.ball_subset_closedBall ((hch_spec B₂ hB₂).2.2.1 L hL₂
          (Metric.mem_closedBall_self hpos.le)))
    refine ⟨K.biUnion ch, ch, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, hch_spec⟩
    · obtain ⟨B, hB⟩ := hKne; obtain ⟨L, hL⟩ := (hch_spec B hB).1
      exact ⟨L, Finset.mem_biUnion.mpr ⟨B, hB, hL⟩⟩
    · intro L hL; obtain ⟨B, hB, hLB⟩ := Finset.mem_biUnion.mp hL
      refine ⟨((hch_spec B hB).2.1 L hLB).1, ((hch_spec B hB).2.1 L hLB).2.trans ?_⟩
      have hBrad := (hKrad B hB).2; rw [pow_succ]; linarith
    · intro L hL; obtain ⟨B, hB, hLB⟩ := Finset.mem_biUnion.mp hL
      exact (((hch_spec B hB).2.2.1 L hLB).trans Metric.ball_subset_closedBall).trans (hKsub B hB)
    · intro L hL; obtain ⟨B, hB, hLB⟩ := Finset.mem_biUnion.mp hL
      exact (hch_spec B hB).2.2.2.1 L hLB
    · rw [Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦ Finset.disjoint_coe.mp (hch_disj hB₁ hB₂ hne),
        Finset.sum_congr rfl fun B hB ↦ (hch_spec B hB).2.2.2.2.1]
      exact hKsum
    · intro L₁ hL₁ L₂ hL₂ hne
      obtain ⟨B₁, hB₁, hLB₁⟩ := Finset.mem_biUnion.mp hL₁
      obtain ⟨B₂, hB₂, hLB₂⟩ := Finset.mem_biUnion.mp hL₂
      by_cases hB : B₁ = B₂
      · subst hB; exact (hch_spec B₁ hB₁).2.2.2.2.2.1 hLB₁ hLB₂ hne
      · exact (hKdisj hB₁ hB₂ hB).mono
          (((hch_spec B₁ hB₁).2.2.1 L₁ hLB₁).trans Metric.ball_subset_closedBall)
          (((hch_spec B₂ hB₂).2.2.1 L₂ hLB₂).trans Metric.ball_subset_closedBall)
    · intro _ L hL; obtain ⟨B, hB, hLB⟩ := Finset.mem_biUnion.mp hL
      exact (hch_spec B hB).2.2.2.2.2.2.1 L hLB
  have hGood0 : GoodLevel 0 {B₀} := by
    refine ⟨Finset.singleton_nonempty B₀, ?_, ?_, ?_, by simp [B₀],
      by simp [Set.pairwiseDisjoint_singleton], fun h ↦ by omega⟩
    · intro B hB; rw [Finset.mem_singleton.mp hB]; simp [B₀]
    · intro B hB; rw [Finset.mem_singleton.mp hB]
    · intro B hB; rw [Finset.mem_singleton.mp hB]; exact ⟨by positivity, le_rfl⟩
  let seq : ∀ n : ℕ, {K : Finset (MtpBall k) // GoodLevel n K} := Nat.rec ⟨{B₀}, hGood0⟩
    (fun n prev ↦ ⟨Classical.choose (hex_step n prev.1 prev.2),
      (Classical.choose_spec (Classical.choose_spec (hex_step n prev.1 prev.2))).1⟩)
  let K : ℕ → Finset (MtpBall k) := fun n ↦ (seq n).1
  have hGood : ∀ n, GoodLevel n (K n) := fun n ↦ (seq n).2
  let children : ℕ → MtpBall k → Finset (MtpBall k) := fun n ↦
    Classical.choose (Classical.choose_spec (hex_step n (K n) (hGood n)))
  have hStep : ∀ n, K (n + 1) = (K n).biUnion (children n) ∧
      ∀ B ∈ K n, ChildOk n B (children n B) := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (hex_step n (K n) (hGood n)))).2
  let hitSum : ℕ → Set (Fin k → ℝ) → ℝ := fun n U ↦
    ∑ E ∈ (K n).filter (fun E ↦ (Metric.closedBall E.center E.rad ∩ U).Nonempty), E.wt
  have hhit_anti : ∀ U : Set (Fin k → ℝ), Antitone (fun n ↦ hitSum n U) := fun U ↦
    antitone_nat_of_succ_le fun n ↦ by
      obtain ⟨hKsucc, hch_spec⟩ := hStep n
      have hch_disj : (K n : Set (MtpBall k)).PairwiseDisjoint
          (fun B ↦ (children n B : Set (MtpBall k))) := by
        intro B₁ hB₁ B₂ hB₂ hne; rw [Function.onFun, Set.disjoint_left]; intro L hL₁ hL₂
        have hpos := ((hch_spec B₁ hB₁).2.1 L hL₁).1
        exact Set.disjoint_left.mp ((hGood n).2.2.2.2.2.1 hB₁ hB₂ hne)
          (Metric.ball_subset_closedBall ((hch_spec B₁ hB₁).2.2.1 L hL₁
            (Metric.mem_closedBall_self hpos.le)))
          (Metric.ball_subset_closedBall ((hch_spec B₂ hB₂).2.2.1 L hL₂
            (Metric.mem_closedBall_self hpos.le)))
      have hfilt_eq : (K (n + 1)).filter (fun E ↦ (Metric.closedBall E.center E.rad ∩ U).Nonempty) =
          (K n).biUnion (fun B ↦
            (children n B).filter (fun E ↦ (Metric.closedBall E.center E.rad ∩ U).Nonempty)) := by
        rw [hKsucc]; ext E; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
      dsimp only [hitSum]
      rw [hfilt_eq, Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
        (Finset.disjoint_coe.mp (hch_disj hB₁ hB₂ hne)).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
      calc ∑ B ∈ K n, ∑ E ∈ (children n B).filter _, E.wt
          ≤ ∑ B ∈ K n, (if (Metric.closedBall B.center B.rad ∩ U).Nonempty then B.wt else 0) :=
            Finset.sum_le_sum fun B hB ↦ by
              split_ifs with hhit
              · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun E hE _ ↦ ((hch_spec B hB).2.2.2.1 E hE).1).trans_eq
                  (hch_spec B hB).2.2.2.2.1
              · have hemp : (children n B).filter
                    (fun E ↦ (Metric.closedBall E.center E.rad ∩ U).Nonempty) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro E hE ⟨z, hzE, hzU⟩
                  exact hhit ⟨z,
                    Metric.ball_subset_closedBall ((hch_spec B hB).2.2.1 E hE hzE), hzU⟩
                rw [hemp, Finset.sum_empty]
        _ = ∑ B ∈ (K n).filter (fun B ↦ (Metric.closedBall B.center B.rad ∩ U).Nonempty), B.wt := by
            rw [Finset.sum_filter]
  have hfrostman : ∀ (u : Fin k → ℝ) {δ : ℝ}, 0 < δ →
      ∃ N_U : ℕ, ∀ n ≥ N_U, hitSum n (Metric.ball u δ) ≤ mtpConst k s * δ ^ s := by
    intro u δ hδ; let U := Metric.ball u δ
    let hitF : ℕ → Finset (MtpBall k) := fun n ↦
      (K n).filter fun E ↦ (Metric.closedBall E.center E.rad ∩ U).Nonempty
    by_cases hex2 : ∃ n : ℕ, 2 ≤ (hitF n).card
    · let nstar : ℕ := Nat.find hex2
      have hnstar_ge2 : 2 ≤ (hitF nstar).card := Nat.find_spec hex2
      have hnstar_pos : 1 ≤ nstar := by
        by_contra h0; have heq0 : nstar = 0 := by omega
        rw [heq0] at hnstar_ge2
        have hle1 : (hitF 0).card ≤ 1 := (Finset.card_filter_le _ _).trans_eq
          (by change ({B₀} : Finset (MtpBall k)).card = 1; simp)
        omega
      let m : ℕ := nstar - 1
      have hm_lt : m < nstar := by dsimp only [m]; omega
      have hm_succ : m + 1 = nstar := by dsimp only [m]; omega
      have hm_le1 : (hitF m).card ≤ 1 := Nat.le_of_lt_succ (not_le.mp (Nat.find_min hex2 hm_lt))
      obtain ⟨hKsucc, hch_spec⟩ := hStep m
      have hm_ne : (hitF m).Nonempty := by
        obtain ⟨L, hL⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) hnstar_ge2)
        dsimp only [hitF] at hL ⊢; rw [← hm_succ, hKsucc] at hL
        obtain ⟨B, hB, hLB⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hL).1
        obtain ⟨z, hzL, hzU⟩ := (Finset.mem_filter.mp hL).2
        exact ⟨B, Finset.mem_filter.mpr ⟨hB, z,
          Metric.ball_subset_closedBall ((hch_spec B hB).2.2.1 L hLB hzL), hzU⟩⟩
      obtain ⟨B, hB_eq⟩ := Finset.card_eq_one.mp (le_antisymm hm_le1 (Finset.one_le_card.mpr hm_ne))
      have hB_mem : B ∈ K m := (Finset.mem_filter.mp (hB_eq ▸ Finset.mem_singleton_self B)).1
      have hfilt_eq : hitF nstar =
          (children m B).filter (fun E ↦ (Metric.closedBall E.center E.rad ∩ U).Nonempty) := by
        dsimp only [hitF]; rw [← hm_succ, hKsucc]; ext L
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        refine ⟨fun ⟨⟨B', hB', hLB'⟩, ⟨z, hzL, hzU⟩⟩ ↦ ?_,
          fun ⟨hLB, hhit⟩ ↦ ⟨⟨B, hB_mem, hLB⟩, hhit⟩⟩
        have hB'_hit : B' ∈ hitF m := Finset.mem_filter.mpr ⟨hB', z,
          Metric.ball_subset_closedBall ((hch_spec B' hB').2.2.1 L hLB' hzL), hzU⟩
        rw [hB_eq, Finset.mem_singleton] at hB'_hit; subst hB'_hit; exact ⟨hLB', z, hzL, hzU⟩
      have hbd_nstar : hitSum nstar U ≤ mtpConst k s * δ ^ s := by
        change ∑ E ∈ hitF nstar, E.wt ≤ _; rw [hfilt_eq]
        exact (hch_spec B hB_mem).2.2.2.2.2.2.2 u hδ _ (Finset.filter_subset _ _)
          (by rwa [← hfilt_eq]) (fun L hL ↦ (Finset.mem_filter.mp hL).2)
      exact ⟨nstar, fun n hn ↦ (hhit_anti U hn).trans hbd_nstar⟩
    · push Not at hex2
      have htend_half : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 4 : ℝ)
      obtain ⟨N_U, hNU⟩ := ((tendsto_order.mp htend_half).2 δ hδ).exists
      refine ⟨N_U, fun n hn ↦ (hhit_anti U hn).trans ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ (hex2 N_U)) with h0 | h1
      · change ∑ E ∈ hitF N_U, E.wt ≤ _; rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        exact mul_nonneg (zero_le_one.trans (one_le_mtpConst k hs0)) (Real.rpow_nonneg hδ.le s)
      · obtain ⟨E, hE_eq⟩ := Finset.card_eq_one.mp h1
        have hE_mem : E ∈ K N_U := (Finset.mem_filter.mp (hE_eq ▸ Finset.mem_singleton_self E)).1
        change ∑ E ∈ hitF N_U, E.wt ≤ _; rw [hE_eq, Finset.sum_singleton]
        calc E.wt ≤ E.rad ^ s := ((hGood N_U).2.2.2.1 E hE_mem).2
          _ ≤ δ ^ s := Real.rpow_le_rpow ((hGood N_U).2.1 E hE_mem).1.le
              (((hGood N_U).2.1 E hE_mem).2.trans hNU.le) hs0.le
          _ ≤ mtpConst k s * δ ^ s :=
              le_mul_of_one_le_left (Real.rpow_nonneg hδ.le s) (one_le_mtpConst k hs0)
  let E : ℕ → Set (Fin k → ℝ) := fun n ↦ ⋃ B ∈ K n, Metric.closedBall B.center B.rad
  let C_cantor : Set (Fin k → ℝ) := ⋂ n : ℕ, E n
  have hE_compact : ∀ n, IsCompact (E n) := fun n ↦
    (K n).finite_toSet.isCompact_biUnion fun B _ ↦ isCompact_closedBall B.center B.rad
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun n z hz ↦ by
    obtain ⟨hKsucc, hch_spec⟩ := hStep n
    dsimp only [E] at hz ⊢; rw [hKsucc] at hz
    obtain ⟨L, hL, hzL⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨B, hB, hLB⟩ := Finset.mem_biUnion.mp hL
    exact Set.mem_iUnion₂.mpr ⟨B, hB,
      Metric.ball_subset_closedBall ((hch_spec B hB).2.2.1 L hLB hzL)⟩
  have hC_compact : IsCompact C_cantor :=
    (hE_compact 0).of_isClosed_subset (isClosed_iInter fun n ↦ (hE_compact n).isClosed)
      (Set.iInter_subset E 0)
  have hC_sub_target : C_cantor ⊆ unitHalfOpenCube k ∩
      Filter.limsup (fun i ↦ Metric.closedBall (x i) (r i)) Filter.atTop := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · obtain ⟨B, hB, hzB⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hz 0)
      exact hB₀_half ((hGood 0).2.2.1 B hB hzB)
    · rw [Filter.limsup_eq_iInf_iSup_of_nat]; refine Set.mem_iInter.mpr fun N ↦ ?_
      obtain ⟨B, hB, hzB⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hz (N + 1))
      obtain ⟨i, hi_ge, hxB, hrB⟩ := (hGood (N + 1)).2.2.2.2.2.2 (by omega) B hB
      exact Set.mem_iUnion₂.mpr ⟨i, by omega, by rwa [hxB, hrB] at hzB⟩
  have hopen_level : ∀ {V : Set (Fin k → ℝ)}, IsOpen V → C_cantor ⊆ V → ∃ N₀ : ℕ, E N₀ ⊆ V := by
    intro V hV hCV; by_contra hall; push Not at hall
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ E n ∩ Vᶜ) (fun n ↦ Set.inter_subset_inter_left Vᶜ (hE_anti (Nat.le_succ n)))
      (fun n ↦ Set.not_subset.mp (hall n)) ((hE_compact 0).inter_right hV.isClosed_compl)
      (fun n ↦ (hE_compact n).isClosed.inter hV.isClosed_compl)
    exact (Set.mem_iInter.mp hz 0).2 (hCV (Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hz n).1))
  have hc_pos : 0 < (1 / 4 : ℝ) ^ s / mtpConst k s :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) s) (zero_lt_one.trans_le (one_le_mtpConst k hs0))
  have hH_ge : ENNReal.ofReal ((1 / 4 : ℝ) ^ s / mtpConst k s) ≤ μH[s] C_cantor := by
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one
      (le_iInf fun t ↦ le_iInf fun hcov ↦ le_iInf fun hdiam ↦ ?_)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hex_eta : ∀ j : ℕ, ∃ η : ℝ, 0 < η ∧
        (Metric.diam (t j) + η) ^ s ≤ Metric.diam (t j) ^ s + (ε : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) := by
      intro j
      obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.mp
        (Real.continuousAt_rpow_const (Metric.diam (t j)) s (Or.inr hs0.le))
        ((ε : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)
      refine ⟨δ / 2, half_pos hδ, ?_⟩
      have hdist := hδp (show dist (Metric.diam (t j) + δ / 2) (Metric.diam (t j)) < δ by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
      rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]
    let η : ℕ → ℝ := fun j ↦ Classical.choose (hex_eta j)
    let V : ℕ → Set (Fin k → ℝ) := fun j ↦
      if h : (t j).Nonempty then Metric.ball h.some (Metric.diam (t j) + η j) else ∅
    have hV_open : ∀ j, IsOpen (V j) := fun j ↦ by
      dsimp only [V]; split_ifs <;> [exact Metric.isOpen_ball; exact isOpen_empty]
    have ht_sub_V : ∀ j, t j ⊆ V j := fun j z hz ↦ by
      have hne : (t j).Nonempty := ⟨z, hz⟩
      dsimp only [V]; simp only [hne, ↓reduceDIte, Metric.mem_ball]
      have hdist : dist z hne.some ≤ Metric.diam (t j) := Metric.dist_le_diam_of_mem
        (Metric.isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam j)))
        hz hne.some_mem
      exact lt_of_le_of_lt hdist (lt_add_of_pos_right _ (Classical.choose_spec (hex_eta j)).1)
    obtain ⟨F, hF_cov⟩ := hC_compact.elim_finite_subcover V hV_open
      (hcov.trans (Set.iUnion_mono ht_sub_V))
    let F' : Finset ℕ := F.filter fun j ↦ (t j).Nonempty
    have hF'_cov : C_cantor ⊆ ⋃ j ∈ F', V j := fun z hz ↦ by
      obtain ⟨j, hjF, hzV⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
      have hjne : (t j).Nonempty := by
        by_contra hemp; dsimp only [V] at hzV; simp only [hemp, ↓reduceDIte] at hzV; exact hzV
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hjF, hjne⟩, hzV⟩
    obtain ⟨N₀, hN₀⟩ := hopen_level (isOpen_biUnion fun j _ ↦ hV_open j) hF'_cov
    have hNU_ex : ∀ j ∈ F', ∃ N_j : ℕ, ∀ n ≥ N_j,
        hitSum n (V j) ≤ mtpConst k s * (Metric.diam (t j) + η j) ^ s := fun j hj ↦ by
      have hjne : (t j).Nonempty := (Finset.mem_filter.mp hj).2
      dsimp only [V]; simp only [hjne, ↓reduceDIte]
      exact hfrostman hjne.some
        (add_pos_of_nonneg_of_pos Metric.diam_nonneg (Classical.choose_spec (hex_eta j)).1)
    let N_fun : ℕ → ℕ := fun j ↦ if hj : j ∈ F' then Classical.choose (hNU_ex j hj) else 0
    let N : ℕ := max N₀ (F'.sup N_fun)
    have hEN_sub : E N ⊆ ⋃ j ∈ F', V j := (hE_anti (le_max_left N₀ _)).trans hN₀
    have hsum_step : (1 / 4 : ℝ) ^ s ≤
        mtpConst k s * ((∑ j ∈ F', Metric.diam (t j) ^ s) + (ε : ℝ)) := by
      have hgeom : ∑ j ∈ F', (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 := by
        have hsum_g : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
            (fun _ _ h ↦ Nat.succ.inj h)
        have htsum : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) = 1 := by
          have hfac : (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) = fun j ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j :=
            funext fun j ↦ by rw [pow_succ']
          rw [hfac, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        exact (hsum_g.sum_le_tsum F' fun _ _ ↦ by positivity).trans_eq htsum
      calc (1 / 4 : ℝ) ^ s = ∑ B ∈ K N, B.wt := ((hGood N).2.2.2.2.1).symm
        _ ≤ ∑ B ∈ F'.biUnion (fun j ↦
              (K N).filter (fun B ↦ (Metric.closedBall B.center B.rad ∩ V j).Nonempty)), B.wt :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun B hB ↦ by
              have hmem : B.center ∈ E N := Set.mem_iUnion₂.mpr
                ⟨B, hB, Metric.mem_closedBall_self ((hGood N).2.1 B hB).1.le⟩
              obtain ⟨j, hj, hcj⟩ := Set.mem_iUnion₂.mp (hEN_sub hmem)
              exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr
                ⟨hB, B.center, Metric.mem_closedBall_self ((hGood N).2.1 B hB).1.le, hcj⟩⟩)
              (fun B hB _ ↦ by
                obtain ⟨_, _, hBK⟩ := Finset.mem_biUnion.mp hB
                exact ((hGood N).2.2.2.1 B (Finset.mem_filter.mp hBK).1).1)
        _ ≤ ∑ j ∈ F', hitSum N (V j) := by
            let f_wt : MtpBall k → ℝ := fun B ↦ max B.wt 0
            have h1 : ∑ B ∈ F'.biUnion (fun j ↦
                (K N).filter (fun B ↦ (Metric.closedBall B.center B.rad ∩ V j).Nonempty)), B.wt =
                ∑ B ∈ F'.biUnion (fun j ↦
                  (K N).filter (fun B ↦ (Metric.closedBall B.center B.rad ∩ V j).Nonempty)),
                  f_wt B := Finset.sum_congr rfl fun B hB ↦ by
                obtain ⟨_, _, hBK⟩ := Finset.mem_biUnion.mp hB
                exact (max_eq_left ((hGood N).2.2.2.1 B (Finset.mem_filter.mp hBK).1).1).symm
            have h2 : ∑ j ∈ F', hitSum N (V j) = ∑ j ∈ F',
                ∑ B ∈ (K N).filter (fun B ↦ (Metric.closedBall B.center B.rad ∩ V j).Nonempty),
                  f_wt B := Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun B hB ↦
                (max_eq_left ((hGood N).2.2.2.1 B (Finset.mem_filter.mp hB).1).1).symm
            rw [h1, h2]
            exact sum_biUnion_le_sum F' _ (fun _ ↦ le_max_right _ _)
        _ ≤ ∑ j ∈ F', mtpConst k s * (Metric.diam (t j) + η j) ^ s :=
            Finset.sum_le_sum fun j hj ↦ by
              have hleN : N_fun j ≤ N := (Finset.le_sup hj).trans (le_max_right _ _)
              dsimp only [N_fun] at hleN; simp only [hj, ↓reduceDIte] at hleN
              exact Classical.choose_spec (hNU_ex j hj) N hleN
        _ = mtpConst k s * ∑ j ∈ F', (Metric.diam (t j) + η j) ^ s := by rw [← Finset.mul_sum]
        _ ≤ mtpConst k s * ∑ j ∈ F', (Metric.diam (t j) ^ s + (ε : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ (Classical.choose_spec (hex_eta j)).2)
              (zero_le_one.trans (one_le_mtpConst k hs0))
        _ = mtpConst k s * ((∑ j ∈ F', Metric.diam (t j) ^ s) +
              (ε : ℝ) * ∑ j ∈ F', (2 : ℝ)⁻¹ ^ (j + 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ mtpConst k s * ((∑ j ∈ F', Metric.diam (t j) ^ s) + (ε : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_right hεR.le hgeom) _)
              (zero_le_one.trans (one_le_mtpConst k hs0))
    have hdiv_real : (1 / 4 : ℝ) ^ s / mtpConst k s ≤
        (∑ j ∈ F', Metric.diam (t j) ^ s) + (ε : ℝ) :=
      (div_le_iff₀ (zero_lt_one.trans_le (one_le_mtpConst k hs0))).mpr (by linarith)
    calc ENNReal.ofReal ((1 / 4 : ℝ) ^ s / mtpConst k s)
        ≤ ENNReal.ofReal ((∑ j ∈ F', Metric.diam (t j) ^ s) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hdiv_real
      _ = ENNReal.ofReal (∑ j ∈ F', Metric.diam (t j) ^ s) + ε := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg s)
            hεR.le, ENNReal.ofReal_coe_nnreal]
      _ = (∑ j ∈ F', ⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ s) + ε := by
          congr 1
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg s]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : (t j).Nonempty := (Finset.mem_filter.mp hj).2
          have hbdd : Metric.ediam (t j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam j)
          rw [ciSup_pos hjne, ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs0.le,
            Metric.diam, ENNReal.ofReal_toReal hbdd]
      _ ≤ (∑' j : ℕ, ⨆ _ : (t j).Nonempty, Metric.ediam (t j) ^ s) + ε := by
          gcongr; exact sum_le_tsum F'
  let s₀ : ℝ≥0 := ⟨s, hs0.le⟩
  have hH_ne0 : μH[(s₀ : ℝ)] C_cantor ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr hc_pos).trans_le hH_ge).ne'
  calc ENNReal.ofReal s = (s₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hs0.le
    _ ≤ dimH C_cantor := le_dimH_of_hausdorffMeasure_ne_zero hH_ne0
    _ ≤ dimH (unitHalfOpenCube k ∩
          Filter.limsup (fun i ↦ Metric.closedBall (x i) (r i)) Filter.atTop) :=
        dimH_mono hC_sub_target

/-! ### Inhomogeneous Jarník–Besicovitch Theorem (Theorem 1.14) -/

private noncomputable def shiftBound {k : ℕ} (y : Fin k → ℝ) : ℕ :=
  (∑ j : Fin k, ⌈|y j|⌉₊) + 2

private noncomputable def approxBoxInt {k : ℕ} (y : Fin k → ℝ) (n : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦
    Finset.Icc (-((n + shiftBound y : ℕ) : ℤ)) ((n + shiftBound y : ℕ) : ℤ)

private lemma card_approxBoxInt_le {k : ℕ} (y : Fin k → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((approxBoxInt y n).card : ℝ) ≤ (4 * (shiftBound y : ℝ) * (n : ℝ)) ^ k := by
  have hBy : 2 ≤ shiftBound y := by dsimp only [shiftBound]; omega
  rw [approxBoxInt, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k
  have hcard_nat : (((n + shiftBound y : ℕ) : ℤ) + 1 - -((n + shiftBound y : ℕ) : ℤ)).toNat =
      2 * (n + shiftBound y) + 1 := by omega
  rw [hcard_nat]
  exact_mod_cast (by nlinarith : 2 * (n + shiftBound y) + 1 ≤ 4 * shiftBound y * n)

private lemma exists_mem_approxBoxInt_of_distInt_lt {k : ℕ} {y x : Fin k → ℝ}
    (hx : x ∈ unitHalfOpenCube k) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ≤ 1)
    (hdist : ∀ j : Fin k, Real.distInt ((n : ℝ) * x j - y j) < δ) :
    ∃ a ∈ approxBoxInt y n, ∀ j : Fin k, |x j - ((a j : ℝ) + y j) / (n : ℝ)| < δ / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let a : Fin k → ℤ := fun j ↦ round ((n : ℝ) * x j - y j)
  refine ⟨a, ?_, fun j ↦ ?_⟩
  · rw [approxBoxInt, Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc]
    have hxj := mem_unitHalfOpenCube.mp hx j
    have hdj : |(n : ℝ) * x j - y j - (a j : ℝ)| < 1 := by
      have hj := hdist j; rw [Real.distInt_def] at hj; exact hj.trans_le hδ
    have hyj : |y j| ≤ (shiftBound y : ℝ) - 2 := by
      have hceil : |y j| ≤ (⌈|y j|⌉₊ : ℝ) := Nat.le_ceil _
      have hsum : ⌈|y j|⌉₊ ≤ ∑ l : Fin k, ⌈|y l|⌉₊ :=
        Finset.single_le_sum (f := fun l ↦ ⌈|y l|⌉₊) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hsumR : (⌈|y j|⌉₊ : ℝ) ≤ ((∑ l : Fin k, ⌈|y l|⌉₊ : ℕ) : ℝ) := Nat.cast_le.mpr hsum
      dsimp only [shiftBound]; push_cast at hsumR ⊢; linarith
    have habs_a : |(a j : ℝ)| ≤ (n : ℝ) + (shiftBound y : ℝ) := by
      have hnx : 0 ≤ (n : ℝ) * x j ∧ (n : ℝ) * x j ≤ (n : ℝ) :=
        ⟨mul_nonneg hnR.le hxj.1, by nlinarith [hxj.2]⟩
      rw [abs_le]; have h1 := abs_lt.mp hdj; have h2 := abs_le.mp hyj
      constructor <;> linarith
    have hcast := abs_le.mp habs_a
    exact ⟨by exact_mod_cast (by push_cast; linarith :
        (-((n + shiftBound y : ℕ) : ℤ) : ℝ) ≤ (a j : ℝ)),
      by exact_mod_cast (by push_cast; linarith : (a j : ℝ) ≤ ((n + shiftBound y : ℕ) : ℤ))⟩
  · have hlt : |(n : ℝ) * x j - y j - (a j : ℝ)| < δ := by
      have hj := hdist j; rwa [Real.distInt_def] at hj
    have heq : x j - ((a j : ℝ) + y j) / (n : ℝ) = ((n : ℝ) * x j - y j - (a j : ℝ)) / (n : ℝ) := by
      field_simp [hnR.ne']; ring
    rw [heq, abs_div, abs_of_pos hnR]
    exact div_lt_div_of_pos_right hlt hnR

private lemma zero_mem_approxBoxInt {k : ℕ} (y : Fin k → ℝ) (n : ℕ) :
    (0 : Fin k → ℤ) ∈ approxBoxInt y n := by
  rw [approxBoxInt, Fintype.mem_piFinset]
  intro _; rw [Finset.mem_Icc]; simp only [Pi.zero_apply]; omega

private lemma dimH_inhomSimulApproxSet_rpow_le {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t)
    (y : Fin k → ℝ) :
    dimH (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) ≤
      ENNReal.ofReal (min (((k : ℝ) + 1) / (t + 1)) (k : ℝ)) := by
  have ht1 : 0 < t + 1 := by linarith
  have hle_k : dimH (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) ≤
      ENNReal.ofReal (k : ℝ) :=
    (dimH_mono (Set.subset_univ _)).trans_eq
      ((Real.dimH_univ_pi_fin k).trans (ENNReal.ofReal_natCast k).symm)
  have hle_frac : dimH (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) ≤
      ENNReal.ofReal (((k : ℝ) + 1) / (t + 1)) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let s : ℝ := ((k : ℝ) + 1) / (t + 1) + (ε : ℝ)
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hs_eq : ENNReal.ofReal (((k : ℝ) + 1) / (t + 1)) + ε = ENNReal.ofReal s := by
      dsimp only [s]; rw [ENNReal.ofReal_add (by positivity) hεR.le, ENNReal.ofReal_coe_nnreal]
    rw [hs_eq]
    let α := Σ n : ℕ, {a : Fin k → ℤ // a ∈ approxBoxInt y (n + 1)}
    have : Countable α := instCountableSigma
    have : Infinite α := Infinite.of_injective
      (fun n : ℕ ↦ (⟨n, ⟨0, zero_mem_approxBoxInt y (n + 1)⟩⟩ : α))
      (fun _ _ h ↦ by simpa using congrArg Sigma.fst h)
    let e : ℕ ≃ α := (Denumerable.ofEncodableOfInfinite α).eqv.symm
    let E_ball : α → Set (Fin k → ℝ) := fun p ↦
      Metric.closedBall (fun j ↦ ((p.2.1 j : ℝ) + y j) / ((p.1 + 1 : ℕ) : ℝ))
        (((p.1 + 1 : ℕ) : ℝ) ^ (-(t + 1)))
    have hsub : inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y ⊆
        Filter.limsup (fun i ↦ E_ball (e i)) Filter.atTop := by
      intro x hx; obtain ⟨hxc, hinf⟩ := mem_inhomSimulApproxSet.mp hx
      have hinf_idx : {i : ℕ | x ∈ E_ball (e i)}.Infinite := by
        by_contra hfin; rw [Set.not_infinite] at hfin
        refine hinf ((hfin.image (fun i ↦ (e i).1 + 1)).subset fun n ⟨hn, hdn⟩ ↦ ?_)
        have hnt1 : (n : ℝ) ^ (-t) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
        obtain ⟨a, ha_box, ha_lt⟩ := exists_mem_approxBoxInt_of_distInt_lt hxc hn hnt1 hdn
        let p : α := ⟨n - 1, ⟨a, by rwa [Nat.sub_add_cancel hn]⟩⟩
        refine ⟨e.symm p, ?_, by simp [p, Nat.sub_add_cancel hn]⟩
        change x ∈ E_ball (e (e.symm p))
        rw [Equiv.apply_symm_apply]; dsimp only [E_ball, p]
        rw [Nat.sub_add_cancel hn, Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
        intro j; rw [Real.dist_eq]
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hpow_eq : (n : ℝ) ^ (-t) / (n : ℝ) = (n : ℝ) ^ (-(t + 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hnR]; congr 1; ring
        exact (ha_lt j).le.trans_eq hpow_eq
      rw [Filter.limsup_eq_iInf_iSup_of_nat]; refine Set.mem_iInter.mpr fun N ↦ ?_
      obtain ⟨i, hi_mem, hi_gt⟩ := (Set.infinite_iff_exists_gt.mp hinf_idx) N
      exact Set.mem_iUnion₂.mpr ⟨i, hi_gt.le, hi_mem⟩
    have hsum_α : Summable (fun p : α ↦ Metric.diam (E_ball p) ^ s) := by
      refine (summable_sigma_of_nonneg (fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg s)).mpr
        ⟨fun _ ↦ Summable.of_finite, ?_⟩
      have hexp_lt : (k : ℝ) - s * (t + 1) < -1 := by
        dsimp only [s]
        have h1 : (((k : ℝ) + 1) / (t + 1) + (ε : ℝ)) * (t + 1) =
            (k : ℝ) + 1 + (ε : ℝ) * (t + 1) := by field_simp [ht1.ne']
        nlinarith
      have hps : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) - s * (t + 1))) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hexp_lt)
      refine Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg s)
        (fun n ↦ ?_) (hps.mul_left ((4 * (shiftBound y : ℝ)) ^ k * (2 : ℝ) ^ s))
      rw [tsum_fintype]
      have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc ∑ a : {a : Fin k → ℤ // a ∈ approxBoxInt y (n + 1)}, Metric.diam (E_ball ⟨n, a⟩) ^ s
          ≤ ∑ _a : {a : Fin k → ℤ // a ∈ approxBoxInt y (n + 1)},
              ((2 : ℝ) ^ s * ((n + 1 : ℕ) : ℝ) ^ (-s * (t + 1))) := Finset.sum_le_sum fun a _ ↦ by
            calc Metric.diam (E_ball ⟨n, a⟩) ^ s
                ≤ (2 * ((n + 1 : ℕ) : ℝ) ^ (-(t + 1))) ^ s :=
                  Real.rpow_le_rpow Metric.diam_nonneg
                    (Metric.diam_closedBall (by positivity)) hs_pos.le
              _ = (2 : ℝ) ^ s * ((n + 1 : ℕ) : ℝ) ^ (-s * (t + 1)) := by
                  rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hnR.le]
                  congr 2; ring
        _ = ((approxBoxInt y (n + 1)).card : ℝ) *
              ((2 : ℝ) ^ s * ((n + 1 : ℕ) : ℝ) ^ (-s * (t + 1))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (shiftBound y : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ k *
              ((2 : ℝ) ^ s * ((n + 1 : ℕ) : ℝ) ^ (-s * (t + 1))) := by
            gcongr; exact card_approxBoxInt_le y (Nat.succ_pos n)
        _ = (4 * (shiftBound y : ℝ)) ^ k * (2 : ℝ) ^ s *
              ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) - s * (t + 1)) := by
            rw [mul_pow, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) k]
            have hadd : ((n + 1 : ℕ) : ℝ) ^ (k : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s * (t + 1)) =
                ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) - s * (t + 1)) := by
              rw [← Real.rpow_add hnR]; congr 1; ring
            rw [← hadd]; ring
    exact (dimH_mono hsub).trans (dimH_limsup_le (fun i ↦ E_ball (e i)) hs_pos
      (fun _ ↦ Metric.isBounded_closedBall.ediam_ne_top) ((Equiv.summable_iff e).mpr hsum_α))
  rcases le_total (((k : ℝ) + 1) / (t + 1)) (k : ℝ) with h | h
  · rw [min_eq_left h]; exact hle_frac
  · rw [min_eq_right h]; exact hle_k

private lemma le_dimH_inhomSimulApproxSet_rpow {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t)
    (y : Fin k → ℝ) :
    ENNReal.ofReal (min (((k : ℝ) + 1) / (t + 1)) (k : ℝ)) ≤
      dimH (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht1 : 0 < t + 1 := by linarith
  by_cases htk : t < 1 / (k : ℝ)
  · have hkt : (k : ℝ) * t < 1 := by rwa [lt_div_iff₀' hkR] at htk
    rw [min_eq_right ((le_div_iff₀ ht1).mpr (by linarith))]
    let η : ℝ := min (1 / 4 : ℝ) ((1 - (k : ℝ) * t) / 2)
    have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
    have hη1 : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hmono : inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - η) / (k : ℝ))) y ⊆
        inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y :=
      inhomSimulApproxSet_mono (fun n hn ↦ Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        ((div_le_iff₀ hkR).mpr (by linarith [min_le_right (1 / 4 : ℝ) ((1 - (k : ℝ) * t) / 2)]))) y
    have hfull : unitCubeLebesgue k (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) = 1 :=
      le_antisymm prob_le_one
        ((volume_inhomSimulApproxSet_rpow_eq_one hk hη0 hη1 y).symm.trans_le (measure_mono hmono))
    have hvol_ne0 : (volume : Measure (Fin k → ℝ))
        (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) ≠ 0 := by
      intro h0
      have h1 : unitCubeLebesgue k (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) = 0 := by
        rw [unitCubeLebesgue_def, Measure.restrict_apply' isClosed_Icc.measurableSet]
        exact measure_mono_null Set.inter_subset_left h0
      rw [hfull] at h1; exact one_ne_zero h1
    have hH_ne0 :
        μH[((k : ℝ≥0) : ℝ)] (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) ≠ 0 := by
      have heq : (μH[(Fintype.card (Fin k) : ℝ)] : Measure (Fin k → ℝ)) = volume :=
        MeasureTheory.hausdorffMeasure_pi_real
      rw [Fintype.card_fin] at heq
      simpa only [NNReal.coe_natCast, heq] using hvol_ne0
    rw [ENNReal.ofReal_natCast]; exact le_dimH_of_hausdorffMeasure_ne_zero hH_ne0
  · push Not at htk
    have hkt_ge : 1 ≤ (k : ℝ) * t := by rwa [div_le_iff₀' hkR] at htk
    rw [min_eq_left ((div_le_iff₀ ht1).mpr (by linarith))]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let L : ℝ := ((k : ℝ) + 1) / (t + 1)
    let lo : ℝ := ((k : ℝ) + 1 / 2) / (t + 1)
    have hlo_lt_L : lo < L := div_lt_div_of_pos_right (by linarith) ht1
    let s : ℝ := max ((lo + L) / 2) (L - (ε : ℝ) / 2)
    have hs_gt_lo : lo < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs_lt_L : s < L := max_lt (by linarith) (by linarith)
    have hs0 : 0 < s := (by dsimp only [lo]; positivity : (0 : ℝ) < lo).trans hs_gt_lo
    have hsk : s < (k : ℝ) := hs_lt_L.trans_le ((div_le_iff₀ ht1).mpr (by linarith))
    have hL_le_sε : L ≤ s + (ε : ℝ) := by linarith [le_max_right ((lo + L) / 2) (L - (ε : ℝ) / 2)]
    let η : ℝ := (k : ℝ) + 1 - s * (t + 1)
    have hη_pos : 0 < η := by dsimp only [η]; linarith [(lt_div_iff₀ ht1).mp hs_lt_L]
    have hη_lt_half : η < 1 / 2 := by dsimp only [η]; linarith [(div_lt_iff₀ ht1).mp hs_gt_lo]
    let η' : ℝ := η / 2
    have hη'0 : 0 < η' := half_pos hη_pos
    have hη'1 : η' < 1 / 2 := by dsimp only [η']; linarith
    let N₀ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (2 * s / η)) + 1)
    have hN₀_ge2 : 2 ≤ N₀ := le_max_left _ _
    let α := Σ n : ℕ, {a : Fin k → ℤ // a ∈ approxBoxInt y (n + N₀)}
    have : Countable α := instCountableSigma
    have : Infinite α := Infinite.of_injective
      (fun n : ℕ ↦ (⟨n, ⟨0, zero_mem_approxBoxInt y (n + N₀)⟩⟩ : α))
      (fun _ _ h ↦ by simpa using congrArg Sigma.fst h)
    let e : ℕ ≃ α := (Denumerable.ofEncodableOfInfinite α).eqv.symm
    let x_seq : ℕ → (Fin k → ℝ) := fun i j ↦ (((e i).2.1 j : ℝ) + y j) / (((e i).1 + N₀ : ℕ) : ℝ)
    let r_seq : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * (((e i).1 + N₀ : ℕ) : ℝ) ^ (-(t + 1))
    have hr_pos : ∀ i, 0 < r_seq i := fun i ↦ by dsimp only [r_seq]; positivity
    have hr_tendsto : Filter.Tendsto r_seq Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      have htend_n : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n + N₀ : ℕ) : ℝ) ^ (-(t + 1)))
          atTop (𝓝 0) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + N₀ : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat N₀))
        have hrp : Filter.Tendsto (fun n : ℕ ↦ (((n + N₀ : ℕ) : ℝ)⁻¹) ^ (t + 1)) atTop (𝓝 0) := by
          simpa [Real.zero_rpow ht1.ne'] using hinv.rpow_const (Or.inr ht1.le)
        have hr_n : Filter.Tendsto (fun n : ℕ ↦ ((n + N₀ : ℕ) : ℝ) ^ (-(t + 1))) atTop (𝓝 0) :=
          hrp.congr fun n ↦ by
            rw [Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
        simpa using hr_n.const_mul (1 / 2 : ℝ)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend_n).2 δ hδ)
      have hbad_fin : {p : α | p.1 < M}.Finite := by
        have heq : {p : α | p.1 < M} = ⋃ n ∈ Finset.range M,
            (fun a : {a : Fin k → ℤ // a ∈ approxBoxInt y (n + N₀)} ↦
              (⟨n, a⟩ : α)) '' Set.univ := by
          ext ⟨n, a⟩
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_image,
            Set.mem_univ, true_and, exists_prop]
          exact ⟨fun h ↦ ⟨n, h, a, rfl⟩, fun ⟨_, hi, _, heq⟩ ↦ by cases heq; exact hi⟩
        rw [heq]; exact (Finset.range M).finite_toSet.biUnion fun _ _ ↦ Set.finite_univ.image _
      obtain ⟨I, hI⟩ := (hbad_fin.preimage e.injective.injOn).bddAbove
      refine ⟨I + 1, fun i hi ↦ ?_⟩
      have hgeM : M ≤ (e i).1 := not_lt.mp fun hlt ↦ by have : i ≤ I := hI hlt; omega
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos i)]; exact hM (e i).1 hgeM
    have hrad_comp : ∀ n : ℕ, N₀ ≤ n →
        (n : ℝ) ^ (-(1 - η') / (k : ℝ)) / (n : ℝ) ≤
          ((1 / 2 : ℝ) * (n : ℝ) ^ (-(t + 1))) ^ (s / (k : ℝ)) := fun n hn ↦ by
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hceil : (2 : ℝ) ^ (2 * s / η) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast (show Nat.ceil ((2 : ℝ) ^ (2 * s / η)) ≤ n by
            have := le_max_right 2 (Nat.ceil ((2 : ℝ) ^ (2 * s / η)) + 1); omega))
      have h2pow : (2 : ℝ) ^ (s / (k : ℝ)) ≤ (n : ℝ) ^ (η / (2 * (k : ℝ))) := by
        have h1 := Real.rpow_le_rpow (by positivity) hceil
          (by positivity : (0 : ℝ) ≤ η / (2 * (k : ℝ)))
        rwa [← Real.rpow_mul two_pos.le, show (2 * s / η) * (η / (2 * (k : ℝ))) = s / (k : ℝ) by
          field_simp [hη_pos.ne', hkR.ne']] at h1
      have hinv : (n : ℝ) ^ (-(η / (2 * (k : ℝ)))) ≤ (1 / 2 : ℝ) ^ (s / (k : ℝ)) := by
        rw [Real.rpow_neg hnR.le, one_div, Real.inv_rpow two_pos.le]
        exact inv_anti₀ (by positivity) h2pow
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hnR.le,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hnR]
      have hexp_eq : -(1 - η') / (k : ℝ) + (-1 : ℝ) =
          -(η / (2 * (k : ℝ))) + -(t + 1) * (s / (k : ℝ)) := by
        dsimp only [η', η]; field_simp [hkR.ne']; ring
      rw [hexp_eq, Real.rpow_add hnR]; exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have hfull_sub : inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - η') / (k : ℝ))) y ⊆
        Filter.limsup (fun i ↦ Metric.ball (x_seq i) (r_seq i ^ (s / (k : ℝ)))) Filter.atTop := by
      intro z hz; obtain ⟨hzc, hinf⟩ := mem_inhomSimulApproxSet.mp hz
      have hinf_ge : {n : ℕ | N₀ ≤ n ∧
          ∀ j : Fin k, Real.distInt ((n : ℝ) * z j - y j) <
            (n : ℝ) ^ (-(1 - η') / (k : ℝ))}.Infinite := by
        refine (hinf.sdiff (Set.finite_Iio N₀)).mono ?_
        rintro n ⟨⟨_, hdn⟩, hn_not⟩; exact ⟨not_lt.mp hn_not, hdn⟩
      have hinf_idx : {i : ℕ | z ∈ Metric.ball (x_seq i) (r_seq i ^ (s / (k : ℝ)))}.Infinite := by
        by_contra hfin; rw [Set.not_infinite] at hfin
        refine hinf_ge ((hfin.image (fun i ↦ (e i).1 + N₀)).subset fun n ⟨hn, hdn⟩ ↦ ?_)
        have hψ1 : (n : ℝ) ^ (-(1 - η') / (k : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n by omega))
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hkR.le)
        obtain ⟨a, ha_box, ha_lt⟩ := exists_mem_approxBoxInt_of_distInt_lt hzc (by omega) hψ1 hdn
        let p : α := ⟨n - N₀, ⟨a, by rwa [Nat.sub_add_cancel hn]⟩⟩
        refine ⟨e.symm p, ?_, by simp [p, Nat.sub_add_cancel hn]⟩
        change z ∈ Metric.ball (x_seq (e.symm p)) (r_seq (e.symm p) ^ (s / (k : ℝ)))
        rw [Metric.mem_ball, dist_pi_lt_iff (Real.rpow_pos_of_pos (hr_pos _) _)]
        intro j; rw [Real.dist_eq]; dsimp only [x_seq, r_seq]; rw [Equiv.apply_symm_apply]
        dsimp only [p]; rw [Nat.sub_add_cancel hn]; exact (ha_lt j).trans_le (hrad_comp n hn)
      rw [Filter.limsup_eq_iInf_iSup_of_nat]; refine Set.mem_iInter.mpr fun M ↦ ?_
      obtain ⟨i, hi_mem, hi_gt⟩ := (Set.infinite_iff_exists_gt.mp hinf_idx) M
      exact Set.mem_iUnion₂.mpr ⟨i, hi_gt.le, hi_mem⟩
    have hfull_ball : unitCubeLebesgue k (Filter.limsup
        (fun i ↦ Metric.ball (x_seq i) (r_seq i ^ (s / (k : ℝ)))) Filter.atTop) = 1 :=
      le_antisymm prob_le_one ((volume_inhomSimulApproxSet_rpow_eq_one hk hη'0 hη'1 y).symm.trans_le
        (measure_mono hfull_sub))
    have htarget_sub : unitHalfOpenCube k ∩
        Filter.limsup (fun i ↦ Metric.closedBall (x_seq i) (r_seq i)) Filter.atTop ⊆
        inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y := by
      rintro z ⟨hzc, hzlim⟩; rw [mem_inhomSimulApproxSet]; refine ⟨hzc, ?_⟩
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hzlim
      have hinf_i : {i : ℕ | z ∈ Metric.closedBall (x_seq i) (r_seq i)}.Infinite := by
        rw [Set.infinite_iff_exists_gt]; intro M
        obtain ⟨i, hi_ge, hzi⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hzlim (M + 1))
        exact ⟨i, hzi, by omega⟩
      by_contra hfin_n; rw [Set.not_infinite] at hfin_n
      let Nset : Set ℕ :=
        {n : ℕ | 1 ≤ n ∧ ∀ j : Fin k, Real.distInt ((n : ℝ) * z j - y j) < (n : ℝ) ^ (-t)}
      let fib : ℕ → Set α := fun n ↦
        (fun a : {a : Fin k → ℤ // a ∈ approxBoxInt y n} ↦
          if h : N₀ ≤ n then (⟨n - N₀, ⟨a.1, by rw [Nat.sub_add_cancel h]; exact a.2⟩⟩ : α)
          else ⟨0, ⟨0, zero_mem_approxBoxInt y (0 + N₀)⟩⟩) '' Set.univ
      have hsub_fib : {i : ℕ | z ∈ Metric.closedBall (x_seq i) (r_seq i)} ⊆
          e ⁻¹' (⋃ n ∈ Nset, fib n) := by
        intro i hi
        have hn_mem : (e i).1 + N₀ ∈ Nset := by
          refine ⟨by omega, fun j ↦ ?_⟩
          have hnR : (0 : ℝ) < (((e i).1 + N₀ : ℕ) : ℝ) := by positivity
          have hdist_j : |z j - x_seq i j| ≤ r_seq i := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist z (x_seq i) j).trans (Metric.mem_closedBall.mp hi)
          have hmul : |(((e i).1 + N₀ : ℕ) : ℝ) * z j - y j - ((e i).2.1 j : ℝ)| ≤
              (((e i).1 + N₀ : ℕ) : ℝ) * r_seq i := by
            have heq : (((e i).1 + N₀ : ℕ) : ℝ) * z j - y j - ((e i).2.1 j : ℝ) =
                (((e i).1 + N₀ : ℕ) : ℝ) * (z j - x_seq i j) := by
              dsimp only [x_seq]; field_simp [hnR.ne']; ring
            rw [heq, abs_mul, abs_of_pos hnR]; exact mul_le_mul_of_nonneg_left hdist_j hnR.le
          have hr_simp : (((e i).1 + N₀ : ℕ) : ℝ) * r_seq i =
              (1 / 2 : ℝ) * (((e i).1 + N₀ : ℕ) : ℝ) ^ (-t) := by
            dsimp only [r_seq]
            have hadd : (((e i).1 + N₀ : ℕ) : ℝ) ^ (1 : ℝ) *
                (((e i).1 + N₀ : ℕ) : ℝ) ^ (-(t + 1)) =
                (((e i).1 + N₀ : ℕ) : ℝ) ^ (-t) := by
              rw [← Real.rpow_add hnR]; congr 1; ring
            rw [Real.rpow_one] at hadd; linarith
          have hpos : (0 : ℝ) < (((e i).1 + N₀ : ℕ) : ℝ) ^ (-t) := Real.rpow_pos_of_pos hnR _
          exact (Real.distInt_le_abs_sub_int _ ((e i).2.1 j)).trans_lt
            (hmul.trans_lt (by rw [hr_simp]; linarith))
        refine Set.mem_preimage.mpr
          (Set.mem_iUnion₂.mpr ⟨(e i).1 + N₀, hn_mem, (e i).2, Set.mem_univ _, ?_⟩)
        simp only [Nat.le_add_left N₀ (e i).1, ↓reduceDIte]
        ext <;> simp
      exact hinf_i (((hfin_n.biUnion fun _ _ ↦ Set.finite_univ.image _).preimage
        e.injective.injOn).subset hsub_fib)
    have hmtp := mass_transference_principle_dimH hk hs0 hsk hr_pos hr_tendsto hfull_ball
    calc ENNReal.ofReal L ≤ ENNReal.ofReal (s + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hL_le_sε
      _ = ENNReal.ofReal s + ε := by
          rw [ENNReal.ofReal_add hs0.le hεR.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ dimH (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) + ε := by
          gcongr; exact hmtp.trans (dimH_mono htarget_sub)

/-- **Theorem 1.14 (`\label{LevesleyThm}`, Inhomogeneous Jarník–Besicovitch Theorem)**: for every
$k \ge 1$, $t \ge 0$, and shift $\mathbf{y} \in \mathbb{R}^k$,
$\dim_{\mathrm{H}}(W_k(n \mapsto n^{-t}, \mathbf{y})) = \min\{(k + 1)/(t + 1), k\}$. -/
theorem dimH_inhomSimulApproxSet_rpow {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t)
    (y : Fin k → ℝ) :
    dimH (inhomSimulApproxSet k (fun n : ℕ ↦ (n : ℝ) ^ (-t)) y) =
      ENNReal.ofReal (min (((k : ℝ) + 1) / (t + 1)) (k : ℝ)) :=
  le_antisymm (dimH_inhomSimulApproxSet_rpow_le hk ht y)
    (le_dimH_inhomSimulApproxSet_rpow hk ht y)

end Papers.arxiv_2412_12070
