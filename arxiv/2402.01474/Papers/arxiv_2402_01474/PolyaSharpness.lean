module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v3, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.MagneticRieszMeans
public import Papers.arxiv_2402_01474.DiskSortedSpectrum

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Sharpness of the Magnetic Pólya-Type `1/2` Excess Bound on General Domains

This module formalizes Section 4.2, Section 4.3, Theorem 2.2, Equation (8), and the equivalence
remark of Matthias Baur and Timo Weidl (*"Eigenvalues of the magnetic Dirichlet Laplacian with
constant magnetic field on disks in the strong field limit"*, `arXiv:2402.01474v3`,
`sn-article.tex`):

1. **Domain inclusion principle (`prop_basics_domain_inclusion_principle`, Lemma 4.4)**:
   monotonicity of variational eigenvalues under domain inclusion `Ω' ⊆ Ω`.
2. **Finite disjoint disk unions (`magnetic_polya_disjoint_disks`, Section 4.2)**:
   lifting the radius-uniform strong-field single-disk Pólya bound to finite disjoint unions of
   translated open disks via component eigenvalue realization.
3. **Vitali finite disk packing (`exists_finite_disjoint_disks_subset_of_volume_ne_top`)**:
   inner exhaustion of any nonempty finite-measure open set `Ω ⊆ ℝ²` up to ratio `1 + η'` by
   finitely many pairwise disjoint open disks.
4. **Sharpness on general domains (`thm_magnetic_polya_general_set`, Theorem 2.2;
   `tendsto_iInf_eigenvalue_div_polya`, Eq. (8); `thm_magnetic_polya_iff_tendsto_iInf`, Remark 1)**:
   for every nonempty finite-measure open set `Ω ⊆ ℝ²`, the infimum over `n ≥ 1` of
   `λ_n(Ω, B) (4 π n / |Ω|)⁻¹` tends to `1 / 2` as `B → +∞`.

All declarations are proved under standard Lean axioms.

## Source correspondence

* `arXiv:2402.01474v3` (`2024-02-02`, `sn-article.tex`):
  - `\label{thm:magnetic_polya_general_set}` (`L356–361`): `thm_magnetic_polya_general_set`.
  - `\label{eq:lim_polya_excess_factor}` (`L376–378`): `tendsto_iInf_eigenvalue_div_polya`.
  - Remark (`L829–830`): `thm_magnetic_polya_iff_tendsto_iInf`.
  - `\label{subsec:proof_of_thm_disjoint_disks}` (`L837–879`): `magnetic_polya_disjoint_disks`.
  - `\label{prop:basics_domain_inclusion_principle}` (`L885–890`):
    `prop_basics_domain_inclusion_principle`.
  - `\label{subsec:proof_of_thm_general_domains}` (`L896–912`):
    `exists_finite_disjoint_disks_subset_of_volume_ne_top`, `thm_magnetic_polya_general_set`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_01474

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Domain Inclusion Principle (Lemma 4.4) -/

/-- **Domain inclusion principle (Lemma 4.4)**:
if `Ω' ≤ Ω` and `Ω'` is nonempty, then `λ_n(Ω, B) ≤ λ_n(Ω', B)` for all `B : ℝ` and `n : ℕ`
(strictly generalizing the paper's `B ≥ 0` hypothesis to all real magnetic field strengths). -/
theorem prop_basics_domain_inclusion_principle
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hsub : Ω' ≤ Ω)
    (hne : (Ω' : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) (n : ℕ) :
    MagneticDirichlet.eigenvalue Ω B n ≤ MagneticDirichlet.eigenvalue Ω' B n :=
  MagneticDirichlet.eigenvalue_anti_domain hsub hne B n

/-! ### Section 2: Finite Disjoint Unions of Disks (Section 4.2) -/

private lemma coe_translateOpen_diskDomain (c : R2) (R : ℝ) :
    (MagneticDirichlet.translateOpen c (diskDomain R) : Set R2) = Metric.ball c R := by
  ext x
  rw [SetLike.mem_coe, MagneticDirichlet.mem_translateOpen_iff, mem_diskDomain, mem_ball,
    dist_eq_norm]

/-- **Strong-field Pólya excess bound on finite disjoint unions of disks (Section 4.2)**:
for any finite family of pairwise disjoint translated open disks `D_i = B(c_i, R_i)` (`R_i > 0`),
their union `Ω = ⨆ i, D_i` satisfies `λ_n(Ω, B) (4 π n / |Ω|)⁻¹ ≤ 1 / 2 + η` for some `n ≥ 1`
whenever `B ≥ B₀`. -/
theorem magnetic_polya_disjoint_disks
    {N : ℕ} [NeZero N] {c : Fin N → EuclideanSpace ℝ (Fin 2)} {R : Fin N → ℝ}
    (hR : ∀ i, 0 < R i)
    (hdisj : Pairwise (Disjoint on fun i ↦
      (MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
        Set (EuclideanSpace ℝ (Fin 2)))))
    {η : ℝ} (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ n : ℕ, 1 ≤ n ∧
      MagneticDirichlet.eigenvalue
          (⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i))) B n *
        (4 * Real.pi * (n : ℝ) /
          volume.real ((⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
            Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ ≤
        1 / 2 + η := by
  let D : Fin N → Opens R2 := fun i ↦ MagneticDirichlet.translateOpen (c i) (diskDomain (R i))
  let Ω : Opens R2 := ⨆ i, D i
  have hne_D : ∀ i, (D i : Set R2).Nonempty := fun i ↦
    (MagneticDirichlet.nonempty_translateOpen_iff (c i) (diskDomain (R i))).mpr
      (nonempty_diskDomain (hR i))
  have hfin_D : ∀ i, volume (D i : Set R2) ≠ ⊤ := fun i ↦ by
    dsimp only [D]
    rw [MagneticDirichlet.volume_translateOpen]
    exact volume_diskDomain_ne_top (R i)
  have hvol_D : ∀ i, volume.real (D i : Set R2) = Real.pi * (R i) ^ 2 := fun i ↦ by
    dsimp only [D]
    rw [Measure.real_def, MagneticDirichlet.volume_translateOpen, ← Measure.real_def,
      volume_real_diskDomain (hR i).le]
  have hvol_D_pos : ∀ i, 0 < volume.real (D i : Set R2) := fun i ↦ by
    rw [hvol_D i]; exact mul_pos Real.pi_pos (sq_pos_of_pos (hR i))
  have hvol_Ω : volume.real (Ω : Set R2) = ∑ i : Fin N, volume.real (D i : Set R2) := by
    rw [Measure.real_def, show (Ω : Set R2) = ⋃ i : Fin N, (D i : Set R2) from Opens.coe_iSup D,
      measure_iUnion hdisj fun i ↦ (D i).isOpen.measurableSet, tsum_fintype,
      ENNReal.toReal_sum fun i _ ↦ hfin_D i]
    rfl
  set V : ℝ := volume.real (Ω : Set R2)
  have hV_pos : 0 < V := by
    rw [hvol_Ω]
    exact Finset.sum_pos (fun i _ ↦ hvol_D_pos i) Finset.univ_nonempty
  have hR_sum : Real.pi * ∑ i : Fin N, (R i) ^ 2 = V := by
    rw [Finset.mul_sum, hvol_Ω]; exact Finset.sum_congr rfl fun i _ ↦ (hvol_D i).symm
  let η₁ : ℝ := η / 2
  let η' : ℝ := η / (1 + η)
  have hη₁ : 0 < η₁ := half_pos hη
  have hη' : 0 < η' := div_pos hη (by linarith)
  have hcomb_eq : (1 / 2 + η₁) * (1 + η') = 1 / 2 + η := by
    dsimp only [η₁, η']; field_simp [show (1 + η : ℝ) ≠ 0 by linarith]; ring
  obtain ⟨ε, hε, N₀, hN₀, hinterval⟩ := exists_eigenvalue_diskDomain_interval_excess_le hη₁
  let B_disk : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin N ↦ 2 * (1 + ε) * (N₀ : ℝ) / (R i) ^ 2
  have hB_disk_pos : 0 < B_disk := by
    have h0 : 0 < 2 * (1 + ε) * (N₀ : ℝ) / (R 0) ^ 2 := by
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN₀)
      have hR0 := hR 0
      positivity
    exact h0.trans_le (Finset.le_sup'
      (fun i : Fin N ↦ 2 * (1 + ε) * (N₀ : ℝ) / (R i) ^ 2) (Finset.mem_univ 0))
  let B_tail : ℝ := 2 * Real.pi * (1 + ε) * (N : ℝ) * (1 + η') / (V * η')
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hB_tail_pos : 0 < B_tail := by have := Real.pi_pos; positivity
  refine ⟨max B_disk B_tail, lt_max_iff.mpr (Or.inl hB_disk_pos), fun B hB ↦ ?_⟩
  have hB_disk : B_disk ≤ B := (le_max_left _ _).trans hB
  have hB_tail : B_tail ≤ B := (le_max_right _ _).trans hB
  have hB_pos : 0 < B := hB_disk_pos.trans_le hB_disk
  let x : Fin N → ℝ := fun i ↦ B * (R i) ^ 2 / (2 * (1 + ε))
  let n_loc : Fin N → ℕ := fun i ↦ Nat.floor (x i)
  have hx_ge : ∀ i, (N₀ : ℝ) ≤ x i := fun i ↦ by
    have hBi : 2 * (1 + ε) * (N₀ : ℝ) / (R i) ^ 2 ≤ B :=
      (Finset.le_sup' (fun j : Fin N ↦ 2 * (1 + ε) * (N₀ : ℝ) / (R j) ^ 2)
        (Finset.mem_univ i)).trans hB_disk
    dsimp only [x]
    rw [le_div_iff₀ (by positivity : 0 < 2 * (1 + ε))]
    have h1 := (div_le_iff₀ (sq_pos_of_pos (hR i))).mp hBi
    linarith
  have hn_loc_ge : ∀ i, N₀ ≤ n_loc i := fun i ↦ Nat.le_floor (hx_ge i)
  have hn_loc_pos : ∀ i, 1 ≤ n_loc i := fun i ↦ hN₀.trans (hn_loc_ge i)
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ (Nat.cast_nonneg N₀).trans (hx_ge i)
  have hdisk_bd : ∀ i, MagneticDirichlet.eigenvalue (D i) B (n_loc i) ≤
      (1 / 2 + η₁) * (4 * Real.pi * (n_loc i : ℝ) / volume.real (D i : Set R2)) := fun i ↦ by
    have hlo : 2 * (1 + ε) * (n_loc i : ℝ) / (R i) ^ 2 ≤ B := by
      have hf : (n_loc i : ℝ) ≤ x i := Nat.floor_le (hx_nonneg i)
      rw [div_le_iff₀ (sq_pos_of_pos (hR i))]
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ε))).mp hf
      linarith
    have hhi : B ≤ 2 * (1 + ε) * ((n_loc i : ℝ) + 1) / (R i) ^ 2 := by
      have hf : x i < (n_loc i : ℝ) + 1 := Nat.lt_floor_add_one (x i)
      rw [le_div_iff₀ (sq_pos_of_pos (hR i))]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * (1 + ε))).mp hf
      linarith
    have hb := hinterval (hR i) (hn_loc_ge i) hlo hhi
    dsimp only [D]
    rw [MagneticDirichlet.eigenvalue_translateOpen, Measure.real_def,
      MagneticDirichlet.volume_translateOpen, ← Measure.real_def]
    exact hb
  obtain ⟨i_star, n, hn1, hsum_le, heig_eq⟩ :=
    MagneticDirichlet.exists_eigenvalue_eq_max_of_pairwiseDisjoint hne_D hfin_D hdisj B hn_loc_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  have hsum_x : ∑ i : Fin N, x i = B * V / (2 * Real.pi * (1 + ε)) := by
    calc ∑ i : Fin N, x i
        = (B / (2 * (1 + ε))) * ∑ i : Fin N, (R i) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [x]; ring
      _ = B * (Real.pi * ∑ i : Fin N, (R i) ^ 2) / (2 * Real.pi * (1 + ε)) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
      _ = B * V / (2 * Real.pi * (1 + ε)) := by rw [hR_sum]
  have hdenom_le : B * V / (2 * Real.pi * (1 + ε)) - (N : ℝ) ≤ (n : ℝ) := by
    have hfl : ∑ i : Fin N, (x i - 1) ≤ ∑ i : Fin N, (n_loc i : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [Nat.lt_floor_add_one (x i)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      hsum_x] at hfl
    have hcast : (∑ i : Fin N, (n_loc i : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hsum_le
    exact hfl.trans hcast
  have htail_ineq : B * V / (2 * Real.pi * (1 + ε)) ≤
      (1 + η') * (B * V / (2 * Real.pi * (1 + ε)) - (N : ℝ)) := by
    have h1 : B_tail * (V * η') ≤ B * (V * η') := mul_le_mul_of_nonneg_right hB_tail (by positivity)
    have h2 : 2 * Real.pi * (1 + ε) * (N : ℝ) * (1 + η') = B_tail * (V * η') := by
      dsimp only [B_tail]; field_simp [hV_pos.ne', hη'.ne']
    have h3 : (N : ℝ) * (1 + η') ≤ B * V / (2 * Real.pi * (1 + ε)) * η' := by
      rw [show B * V / (2 * Real.pi * (1 + ε)) * η' = B * V * η' / (2 * Real.pi * (1 + ε)) by ring,
        le_div_iff₀ (by positivity : 0 < 2 * Real.pi * (1 + ε))]
      linarith
    linarith
  have histar_bd : (n_loc i_star : ℝ) / volume.real (D i_star : Set R2) * V ≤
      B * V / (2 * Real.pi * (1 + ε)) := by
    have hf : (n_loc i_star : ℝ) ≤ x i_star := Nat.floor_le (hx_nonneg i_star)
    have heq_V : x i_star / volume.real (D i_star : Set R2) * V =
        B * V / (2 * Real.pi * (1 + ε)) := by
      rw [hvol_D i_star]
      dsimp only [x]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hRi : R i_star ≠ 0 := (hR i_star).ne'
      have h1ε : 1 + ε ≠ 0 := by linarith
      field_simp
    rw [← heq_V]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hf (hvol_D_pos i_star).le) hV_pos.le
  have hratio_le : (n_loc i_star : ℝ) / volume.real (D i_star : Set R2) * (V / (n : ℝ)) ≤
      1 + η' := by
    rw [show (n_loc i_star : ℝ) / volume.real (D i_star : Set R2) * (V / (n : ℝ)) =
        ((n_loc i_star : ℝ) / volume.real (D i_star : Set R2) * V) / (n : ℝ) by ring,
      div_le_iff₀ hn_pos]
    exact histar_bd.trans (htail_ineq.trans (mul_le_mul_of_nonneg_left hdenom_le (by positivity)))
  refine ⟨n, hn1, ?_⟩
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc MagneticDirichlet.eigenvalue Ω B n * (4 * Real.pi * (n : ℝ) / V)⁻¹
      = MagneticDirichlet.eigenvalue (D i_star) B (n_loc i_star) *
          (V / (4 * Real.pi * (n : ℝ))) := by
        rw [heig_eq, inv_div]
    _ ≤ ((1 / 2 + η₁) * (4 * Real.pi * (n_loc i_star : ℝ) / volume.real (D i_star : Set R2))) *
          (V / (4 * Real.pi * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (hdisk_bd i_star) (by positivity)
    _ = (1 / 2 + η₁) *
          ((n_loc i_star : ℝ) / volume.real (D i_star : Set R2) * (V / (n : ℝ))) := by
        field_simp
    _ ≤ (1 / 2 + η₁) * (1 + η') := mul_le_mul_of_nonneg_left hratio_le (by positivity)
    _ = 1 / 2 + η := hcomb_eq

/-! ### Section 3: Vitali Disk Packing and General-Domain Sharpness (Theorem 2.2 & Eq. (8)) -/

/-- **Vitali finite disk packing**: every nonempty open set `Ω ⊆ ℝ²` of finite Lebesgue measure
contains finitely many (`N ≥ 1`) pairwise disjoint translated open disks `D_i` whose total area
satisfies `|Ω| / |⋃ i, D_i| ≤ 1 + η'`. -/
theorem exists_finite_disjoint_disks_subset_of_volume_ne_top
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) {η' : ℝ} (hη' : 0 < η') :
    ∃ (N : ℕ) (_ : NeZero N) (c : Fin N → EuclideanSpace ℝ (Fin 2)) (R : Fin N → ℝ),
      (∀ i, 0 < R i) ∧
      Pairwise (Disjoint on fun i ↦
        (MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
          Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) ≤ Ω) ∧
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
        volume.real ((⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
          Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ≤
        1 + η' := by
  let t : Set (R2 × ℝ) := {p : R2 × ℝ | 0 < p.2 ∧ closedBall p.1 p.2 ⊆ (Ω : Set R2)}
  have hB : ∀ p ∈ t, closedBall p.1 p.2 ⊆ closedBall p.1 p.2 := fun _ _ ↦ Subset.rfl
  have hμB : ∀ p ∈ t, volume (closedBall p.1 (3 * p.2)) ≤
      (9 : ℝ≥0) * volume (closedBall p.1 p.2) := fun p hp ↦ by
    rw [EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two,
      ENNReal.ofReal_mul (by norm_num), mul_pow,
      show ENNReal.ofReal 3 ^ 2 = ((9 : ℝ≥0) : ℝ≥0∞) by
        rw [← ENNReal.ofReal_pow (by norm_num), show (3 : ℝ) ^ 2 = (9 : ℕ) by norm_num,
          ENNReal.ofReal_natCast]; norm_cast,
      mul_assoc]
  have hint : ∀ p ∈ t, (interior (closedBall p.1 p.2)).Nonempty := fun p hp ↦
    ⟨p.1, mem_interior.mpr ⟨ball p.1 p.2, ball_subset_closedBall, isOpen_ball, mem_ball_self hp.1⟩⟩
  have hcl : ∀ p ∈ t, IsClosed (closedBall p.1 p.2) := fun _ _ ↦ isClosed_closedBall
  have hfine : ∀ x ∈ (Ω : Set R2), ∀ ε > (0 : ℝ), ∃ p ∈ t, p.2 ≤ ε ∧ p.1 = x := by
    intro x hx ε hε
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    refine ⟨(x, min (ε / 2) (δ / 2)), ⟨lt_min (half_pos hε) (half_pos hδ), ?_⟩,
      (min_le_left _ _).trans (half_le_self hε.le), rfl⟩
    exact (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ))).trans hsub
  obtain ⟨u, hu_sub, hu_count, hu_disj, hu_null⟩ :=
    Vitali.exists_disjoint_covering_ae volume (Ω : Set R2) t 9 Prod.snd Prod.fst
      (fun p ↦ closedBall p.1 p.2) hB hμB hint hcl hfine
  have hsub_u : (⋃ p ∈ u, closedBall p.1 p.2) ⊆ (Ω : Set R2) :=
    iUnion₂_subset fun p hp ↦ (hu_sub hp).2
  have hvol_union : volume (⋃ p ∈ u, closedBall p.1 p.2) = volume (Ω : Set R2) := by
    refine le_antisymm (measure_mono hsub_u) ?_
    have hcov : (Ω : Set R2) ⊆ (⋃ p ∈ u, closedBall p.1 p.2) ∪
        ((Ω : Set R2) \ ⋃ p ∈ u, closedBall p.1 p.2) := fun x hx ↦ by
      by_cases hmem : x ∈ ⋃ p ∈ u, closedBall p.1 p.2
      · exact Or.inl hmem
      · exact Or.inr ⟨hx, hmem⟩
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hu_null, add_zero]))
  have htsum_eq : ∑' p : u, volume (ball p.1.1 p.1.2) = volume (Ω : Set R2) := by
    have hball_eq : ∀ p : u, volume (ball p.1.1 p.1.2) = volume (closedBall p.1.1 p.1.2) :=
      fun p ↦ by
        rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_closedBall_fin_two]
    simp_rw [hball_eq]
    rw [← measure_biUnion hu_count hu_disj fun _ _ ↦ measurableSet_closedBall, hvol_union]
  have hV_pos : 0 < volume.real (Ω : Set R2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  have hlt_vol : ENNReal.ofReal ((1 + η')⁻¹ * volume.real (Ω : Set R2)) < volume (Ω : Set R2) := by
    rw [← ENNReal.ofReal_toReal hfin, ← Measure.real_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hV_pos).mpr
      (mul_lt_of_lt_one_left hV_pos (inv_lt_one_of_one_lt₀ (by linarith)))
  rw [← htsum_eq, tsum_eq_iSup_sum, lt_iSup_iff] at hlt_vol
  obtain ⟨s, hs⟩ := hlt_vol
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hs
    exact (not_lt_of_ge (by positivity)) hs
  let N : ℕ := s.card
  have : NeZero N := ⟨hs_ne.card_pos.ne'⟩
  let e : Fin N ≃ s := s.equivFin.symm
  let c : Fin N → R2 := fun i ↦ (e i).1.1.1
  let R : Fin N → ℝ := fun i ↦ (e i).1.1.2
  have hR_pos : ∀ i, 0 < R i := fun i ↦ (hu_sub (e i).1.2).1
  have hdisj_D : Pairwise (Disjoint on fun i ↦
      (MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) : Set R2)) := by
    intro i j hij
    simp_rw [coe_translateOpen_diskDomain]
    have hne_u : ((e i).1 : R2 × ℝ) ≠ (e j).1 := by
      intro heq
      exact hij (e.injective (Subtype.ext (Subtype.ext heq)))
    exact (hu_disj (e i).1.2 (e j).1.2 hne_u).mono ball_subset_closedBall ball_subset_closedBall
  have hsub_D : ∀ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) ≤ Ω := fun i ↦ by
    change (MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) : Set R2) ⊆ (Ω : Set R2)
    rw [coe_translateOpen_diskDomain]
    exact ball_subset_closedBall.trans (hu_sub (e i).1.2).2
  have hvol_iSup : volume ((⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
      Opens R2) : Set R2) = ∑ p ∈ s, volume (ball p.1.1 p.1.2) := by
    rw [Opens.coe_iSup, measure_iUnion hdisj_D fun i ↦
      (MagneticDirichlet.translateOpen (c i) (diskDomain (R i))).isOpen.measurableSet, tsum_fintype]
    simp_rw [coe_translateOpen_diskDomain]
    rw [Fintype.sum_equiv e (fun i ↦ volume (ball (c i) (R i)))
      (fun p : s ↦ volume (ball p.1.1.1 p.1.1.2)) fun _ ↦ rfl]
    exact Finset.sum_coe_sort s fun p : u ↦ volume (ball p.1.1 p.1.2)
  have hfin_iSup : volume ((⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
      Opens R2) : Set R2) ≠ ⊤ := by
    rw [hvol_iSup]
    exact (ENNReal.sum_lt_top.mpr fun p _ ↦
      (by rw [EuclideanSpace.volume_ball_fin_two]
          exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
            ENNReal.ofReal_lt_top)).ne
  have hle_real : (1 + η')⁻¹ * volume.real (Ω : Set R2) ≤
      volume.real ((⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
        Opens R2) : Set R2) := by
    rw [Measure.real_def (s := ((⨆ i, MagneticDirichlet.translateOpen (c i)
      (diskDomain (R i)) : Opens R2) : Set R2))]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin_iSup).mp (hvol_iSup ▸ hs.le)
  have hiSup_pos : 0 < volume.real ((⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
      Opens R2) : Set R2) :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith)) hV_pos) hle_real
  refine ⟨N, inferInstance, c, R, hR_pos, hdisj_D, hsub_D, ?_⟩
  rw [div_le_iff₀ hiSup_pos]
  calc volume.real (Ω : Set R2)
      = (1 + η') * ((1 + η')⁻¹ * volume.real (Ω : Set R2)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    _ ≤ (1 + η') * volume.real ((⨆ i, MagneticDirichlet.translateOpen (c i) (diskDomain (R i)) :
          Opens R2) : Set R2) := mul_le_mul_of_nonneg_left hle_real (by linarith)

/-- **Sharpness of the `1 / 2` magnetic Pólya bound on general finite-measure domains
(Theorem 2.2)**:
for every nonempty open set `Ω ⊆ ℝ²` of finite measure and every `η > 0`, there exists `B₀ > 0`
such that for every `B ≥ B₀`, some eigenvalue index `n ≥ 1` satisfies
`1 / 2 ≤ λ_n(Ω, B) (4 π n / |Ω|)⁻¹ ≤ 1 / 2 + η`. -/
theorem thm_magnetic_polya_general_set
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ n : ℕ, 1 ≤ n ∧
      (1 / 2 : ℝ) ≤ MagneticDirichlet.eigenvalue Ω B n *
        (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ ∧
      MagneticDirichlet.eigenvalue Ω B n *
        (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ ≤
        1 / 2 + η := by
  have hV_pos : 0 < volume.real (Ω : Set R2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  let η₁ : ℝ := η / 2
  let η' : ℝ := η / (1 + η)
  have hη₁ : 0 < η₁ := half_pos hη
  have hη' : 0 < η' := div_pos hη (by linarith)
  have hcomb_eq : (1 / 2 + η₁) * (1 + η') = 1 / 2 + η := by
    dsimp only [η₁, η']; field_simp [show (1 + η : ℝ) ≠ 0 by linarith]; ring
  obtain ⟨N, hNe, c, R, hR, hdisj, hsub, hvol_ratio⟩ :=
    exists_finite_disjoint_disks_subset_of_volume_ne_top hne hfin hη'
  let D : Fin N → Opens R2 := fun i ↦ MagneticDirichlet.translateOpen (c i) (diskDomain (R i))
  let Ω' : Opens R2 := ⨆ i, D i
  have hsub' : Ω' ≤ Ω := iSup_le hsub
  have hne' : (Ω' : Set R2).Nonempty := by
    obtain ⟨x, hx⟩ := (MagneticDirichlet.nonempty_translateOpen_iff (c 0) (diskDomain (R 0))).mpr
      (nonempty_diskDomain (hR 0))
    exact ⟨x, Opens.mem_iSup.mpr ⟨0, hx⟩⟩
  have hfin' : volume (Ω' : Set R2) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hsub')
  have hV'_pos : 0 < volume.real (Ω' : Set R2) :=
    ENNReal.toReal_pos (Ω'.isOpen.measure_pos volume hne').ne' hfin'
  obtain ⟨B₀, hB₀, hdisj_bd⟩ := magnetic_polya_disjoint_disks hR hdisj hη₁
  refine ⟨B₀, hB₀, fun B hB ↦ ?_⟩
  obtain ⟨n, hn, hΩ'_bd⟩ := hdisj_bd B hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlow : (1 / 2 : ℝ) ≤ MagneticDirichlet.eigenvalue Ω B n *
      (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set R2))⁻¹ := by
    have hpol := MagneticDirichlet.eigenvalue_ge_polya_half hfin hne B hn
    exact (le_mul_inv_iff₀ (by positivity : 0 < 4 * Real.pi * (n : ℝ) /
      volume.real (Ω : Set R2))).mpr hpol
  have hmon : MagneticDirichlet.eigenvalue Ω B n ≤ MagneticDirichlet.eigenvalue Ω' B n :=
    prop_basics_domain_inclusion_principle hsub' hne' B n
  have hhi : MagneticDirichlet.eigenvalue Ω B n *
      (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set R2))⁻¹ ≤ 1 / 2 + η := by
    calc MagneticDirichlet.eigenvalue Ω B n * (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set R2))⁻¹
        ≤ MagneticDirichlet.eigenvalue Ω' B n *
            (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set R2))⁻¹ :=
          mul_le_mul_of_nonneg_right hmon (by positivity)
      _ = (MagneticDirichlet.eigenvalue Ω' B n *
            (4 * Real.pi * (n : ℝ) / volume.real (Ω' : Set R2))⁻¹) *
            (volume.real (Ω : Set R2) / volume.real (Ω' : Set R2)) := by
          field_simp
      _ ≤ (1 / 2 + η₁) * (1 + η') :=
          mul_le_mul hΩ'_bd hvol_ratio (by positivity) (by positivity)
      _ = 1 / 2 + η := hcomb_eq
  exact ⟨n, hn, hlow, hhi⟩

/-- **Strong-field limit of the normalized Pólya excess infimum (Equation (8))**:
`lim_{B → +∞} inf_{n ≥ 1} λ_n(Ω, B) (4 π n / |Ω|)⁻¹ = 1 / 2`. -/
theorem tendsto_iInf_eigenvalue_div_polya
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) :
    Tendsto (fun B : ℝ ↦ ⨅ n : {k : ℕ // 1 ≤ k},
        MagneticDirichlet.eigenvalue Ω B n.1 *
          (4 * Real.pi * (n.1 : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))⁻¹)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hV_pos : 0 < volume.real (Ω : Set R2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  have hlow_all : ∀ B : ℝ, ∀ n : {k : ℕ // 1 ≤ k}, (1 / 2 : ℝ) ≤
      MagneticDirichlet.eigenvalue Ω B n.1 *
        (4 * Real.pi * (n.1 : ℝ) / volume.real (Ω : Set R2))⁻¹ := fun B n ↦ by
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (zero_lt_one.trans_le n.2)
    exact (le_mul_inv_iff₀ (by positivity : 0 < 4 * Real.pi * (n.1 : ℝ) /
      volume.real (Ω : Set R2))).mpr (MagneticDirichlet.eigenvalue_ge_polya_half hfin hne B n.2)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨B₀, _, hB₀⟩ := thm_magnetic_polya_general_set hne hfin (half_pos hε)
  refine ⟨B₀, fun B hB ↦ ?_⟩
  obtain ⟨n, hn, _, hhi⟩ := hB₀ B hB
  have hge : (1 / 2 : ℝ) ≤ ⨅ m : {k : ℕ // 1 ≤ k}, MagneticDirichlet.eigenvalue Ω B m.1 *
      (4 * Real.pi * (m.1 : ℝ) / volume.real (Ω : Set R2))⁻¹ :=
    le_ciInf fun m ↦ hlow_all B m
  have hle : (⨅ m : {k : ℕ // 1 ≤ k}, MagneticDirichlet.eigenvalue Ω B m.1 *
      (4 * Real.pi * (m.1 : ℝ) / volume.real (Ω : Set R2))⁻¹) ≤ 1 / 2 + ε / 2 :=
    (ciInf_le ⟨(1 / 2 : ℝ), Set.forall_mem_range.mpr (hlow_all B)⟩ ⟨n, hn⟩).trans hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Equivalence between Theorem 2.2 and Equation (8) (Remark, `sn-article.tex:829-830`)**:
the strong-field `(1 / 2 + η)` Pólya excess bound of Theorem 2.2 holds if and only if the infimum
over `n ≥ 1` of the normalized eigenvalues converges to `1 / 2` as `B → +∞`. -/
theorem thm_magnetic_polya_iff_tendsto_iInf
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) :
    (∀ η > 0, ∃ B₀ > 0, ∀ B ≥ B₀, ∃ n : ℕ, 1 ≤ n ∧
      (1 / 2 : ℝ) ≤ MagneticDirichlet.eigenvalue Ω B n *
        (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ ∧
      MagneticDirichlet.eigenvalue Ω B n *
        (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ ≤
        1 / 2 + η) ↔
      Tendsto (fun B : ℝ ↦ ⨅ n : {k : ℕ // 1 ≤ k},
          MagneticDirichlet.eigenvalue Ω B n.1 *
            (4 * Real.pi * (n.1 : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))⁻¹)
        atTop (𝓝 (1 / 2 : ℝ)) := by
  have hV_pos : 0 < volume.real (Ω : Set R2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  have hlow_all : ∀ B : ℝ, ∀ n : {k : ℕ // 1 ≤ k}, (1 / 2 : ℝ) ≤
      MagneticDirichlet.eigenvalue Ω B n.1 *
        (4 * Real.pi * (n.1 : ℝ) / volume.real (Ω : Set R2))⁻¹ := fun B n ↦ by
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (zero_lt_one.trans_le n.2)
    exact (le_mul_inv_iff₀ (by positivity : 0 < 4 * Real.pi * (n.1 : ℝ) /
      volume.real (Ω : Set R2))).mpr (MagneticDirichlet.eigenvalue_ge_polya_half hfin hne B n.2)
  refine ⟨fun _ ↦ tendsto_iInf_eigenvalue_div_polya hne hfin, fun htend η hη ↦ ?_⟩
  obtain ⟨B₁, hB₁⟩ := Metric.tendsto_atTop.mp htend η hη
  refine ⟨max B₁ 1, lt_max_iff.mpr (Or.inr one_pos), fun B hB ↦ ?_⟩
  have hlt : (⨅ m : {k : ℕ // 1 ≤ k}, MagneticDirichlet.eigenvalue Ω B m.1 *
      (4 * Real.pi * (m.1 : ℝ) / volume.real (Ω : Set R2))⁻¹) < 1 / 2 + η := by
    have := (abs_lt.mp (Real.dist_eq _ _ ▸ hB₁ B ((le_max_left _ _).trans hB))).2
    linarith
  obtain ⟨_, ⟨⟨n, hn⟩, rfl⟩, hlt_n⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  exact ⟨n, hn, hlow_all B ⟨n, hn⟩, hlt_n.le⟩

end Papers.arxiv_2402_01474
