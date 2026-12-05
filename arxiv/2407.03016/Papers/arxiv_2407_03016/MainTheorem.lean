module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2407_03016.ConditionalCurve
public import Papers.arxiv_2407_03016.OffspringConsistency
public import Papers.arxiv_2407_03016.StrictOffspring

/-!
# Existence of Refining Set Populations, the Convex Peano Curve, and Convex Surjections

Completes the main theorems of Paszkiewicz's construction under standard Lean axioms: affine
normalization to $[-1, 1]^2$ with diameter at most $1$, the unconditional refining hierarchy of set
populations with vanishing cell diameter, existence of convex Peano curves for all nonempty closed
bounded convex planar sets (non-resting whenever the interior is nonempty), continuous convex-set
preserving surjections from real or complex topological vector spaces, and concrete witnesses on
the unit square, unit disc, and complex plane.

## Main declarations

* `exists_refining_setPopulations`: unconditional existence of a refining hierarchy of set
  populations $\mathbf{t}(j) \in \mathcal{T}^{M(j)}$ filling any $T \in \mathcal{T}$ with
  $d(\mathbf{t}(j)) \to 0$.
* `exists_nonResting_convexPeanoCurve_of_mem_compactConvexBodies`: existence of a non-resting
  convex Peano curve filling any $T \in \mathcal{T}$.
* `exists_convexPeanoCurve`: existence of a convex Peano curve filling any nonempty closed bounded
  convex planar set $T \subseteq \mathbb{R}^2$, non-resting when $\mathrm{int}(T) \ne \emptyset$.
* `clamp01`, `peanoExtend`, `exists_continuous_convex_surjection_of_nonconstant_clm`: clamping
  extension $g : \mathbb{R} \to T$ and existence of continuous surjections $h : X \to T$ mapping
  $K$ onto $T$ and preserving convexity on all convex subsets of $K$.
* `unitSquare_mem_compactConvexBodies`, `exists_nonResting_convexPeanoCurve_unitSquare`,
  `exists_nonResting_convexPeanoCurve_unitDisc`,
  `exists_nonAffine_continuous_convex_surjection_complex`: concrete unconditional witnesses on
  $[-1, 1]^2$, $\overline{B}(0, 1)$, and $\mathbb{C}$.

## Source correspondence

* `exists_refining_setPopulations`:  in `main.tex`
  lines 2283–2318 (`arXiv:2407.03016v1`).
* `exists_nonResting_convexPeanoCurve_of_mem_compactConvexBodies`, `exists_convexPeanoCurve`:
   in `main.tex` lines 248–253 and 2322
  (`arXiv:2407.03016v1`).
* `clamp01`, `peanoExtend`, `exists_continuous_convex_surjection_of_nonconstant_clm`,
  `exists_nonAffine_continuous_convex_surjection_complex`:  and concluding remark
  in `main.tex` lines 2328–2347 (`arXiv:2407.03016v1`).

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2407_03016

/-! ### 1. Affine normalization to `unitSquare` with diameter at most `1` -/

private theorem affine_image_eq_vadd_smul (c : Plane) (r : ℝ) (s : Set Plane) :
    (fun q : Plane ↦ c + r • q) '' s = c +ᵥ r • s := by
  ext p
  simp [Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]

private theorem exists_normalized_compactConvexBody {T : Set Plane}
    (hT : T ∈ compactConvexBodies) :
    ∃ (p₀ : Plane) (R : ℝ), 0 < R ∧
      let T₀ : Set Plane := (fun p : Plane ↦ R⁻¹ • (p - p₀)) '' T
      T₀ ∈ compactConvexBodies ∧ T₀ ⊆ unitSquare ∧ Metric.diam T₀ ≤ 1 ∧
      (fun q : Plane ↦ p₀ + R • q) '' T₀ = T := by
  obtain ⟨p₀, hp₀⟩ := nonempty_of_mem_compactConvexBodies hT
  have hT_bdd := isBounded_of_mem_compactConvexBodies hT
  let R : ℝ := max 1 (Metric.diam T) + 1
  have hR_gt1 : 1 < R := by
    have : 1 ≤ max 1 (Metric.diam T) := le_max_left _ _
    dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hdiam_le_R : Metric.diam T ≤ R := by
    have : Metric.diam T ≤ max 1 (Metric.diam T) := le_max_right _ _
    dsimp only [R]; linarith
  refine ⟨p₀, R, hR_pos, ?_⟩
  intro T₀
  have hT₀_eq : T₀ = (-(R⁻¹ • p₀)) +ᵥ R⁻¹ • T := by
    rw [← affine_image_eq_vadd_smul]
    ext q; simp [T₀, sub_eq_neg_add]
  have hT₀_body : T₀ ∈ compactConvexBodies := by
    rw [hT₀_eq]
    exact vadd_smul_mem_compactConvexBodies hT (-(R⁻¹ • p₀)) (inv_ne_zero hR_pos.ne')
  have hT₀_sq : T₀ ⊆ unitSquare := by
    rintro _ ⟨p, hp, rfl⟩
    have hdist : dist p p₀ ≤ Metric.diam T := Metric.dist_le_diam_of_mem hT_bdd hp hp₀
    have hnorm : ‖R⁻¹ • (p - p₀)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), ← dist_eq_norm]
      calc R⁻¹ * dist p p₀ ≤ R⁻¹ * R :=
            mul_le_mul_of_nonneg_left (hdist.trans hdiam_le_R) (inv_nonneg.mpr hR_pos.le)
        _ = 1 := inv_mul_cancel₀ hR_pos.ne'
    exact mem_unitSquare_iff.mpr
      ⟨abs_le.mp ((abs_coord_zero_le_norm _).trans hnorm),
       abs_le.mp ((abs_coord_one_le_norm _).trans hnorm)⟩
  have hT₀_diam : Metric.diam T₀ ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
    have hdist : dist p₁ p₂ ≤ Metric.diam T := Metric.dist_le_diam_of_mem hT_bdd hp₁ hp₂
    have hsub : R⁻¹ • (p₁ - p₀) - R⁻¹ • (p₂ - p₀) = R⁻¹ • (p₁ - p₂) := by
      rw [← smul_sub]; congr 1; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
      ← dist_eq_norm]
    calc R⁻¹ * dist p₁ p₂ ≤ R⁻¹ * R :=
          mul_le_mul_of_nonneg_left (hdist.trans hdiam_le_R) (inv_nonneg.mpr hR_pos.le)
      _ = 1 := inv_mul_cancel₀ hR_pos.ne'
  have hinv_img : (fun q : Plane ↦ p₀ + R • q) '' T₀ = T := by
    ext p
    simp only [T₀, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, add_sub_cancel]
    · intro hp
      refine ⟨R⁻¹ • (p - p₀), ⟨p, hp, rfl⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, add_sub_cancel]
  exact ⟨hT₀_body, hT₀_sq, hT₀_diam, hinv_img⟩

private theorem isSetPopulation_affine_image {N : ℕ} {s : Fin N → Set Plane}
    (hs : IsSetPopulation s) (p₀ : Plane) {R : ℝ} (hR : R ≠ 0) :
    IsSetPopulation (fun k ↦ (fun q : Plane ↦ p₀ + R • q) '' s k) := by
  refine isSetPopulation_iff.mpr fun k j hkj ↦ ?_
  have hunion : seqUnion (fun i ↦ (fun q : Plane ↦ p₀ + R • q) '' s i) k j =
      (fun q : Plane ↦ p₀ + R • q) '' seqUnion s k j := by
    rw [seqUnion_def, seqUnion_def, Set.image_iUnion₂]
  rw [hunion, affine_image_eq_vadd_smul]
  exact vadd_smul_mem_compactConvexBodies ((isSetPopulation_iff.mp hs) k j hkj) p₀ hR

private theorem seqDiam_affine_image_le {N : ℕ} (hN : 0 < N) {s : Fin N → Set Plane}
    (hs : IsSetPopulation s) (p₀ : Plane) {R : ℝ} (hR : 0 < R) :
    seqDiam (fun k ↦ (fun q : Plane ↦ p₀ + R • q) '' s k) ≤ R * seqDiam s := by
  refine (seqDiam_le_iff hN).mpr fun k ↦ ?_
  have hk_bdd : Bornology.IsBounded (s k) :=
    isBounded_of_mem_compactConvexBodies (mem_IsSetPopulation_single hs k)
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg hR.le (seqDiam_nonneg s)) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hsub : (p₀ + R • x) - (p₀ + R • y) = R • (x - y) := by rw [smul_sub]; abel
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hR.le, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    ((Metric.dist_le_diam_of_mem hk_bdd hx hy).trans (diam_le_seqDiam s k)) hR.le

/-! ### 2. Refining hierarchy of set populations (`exists_refining_setPopulations`) -/

private theorem init_soulPopulation {T₀ : Set Plane} (hT₀ : T₀ ∈ compactConvexBodies)
    {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    let t : Fin 2 → Set Plane := fun _ ↦ T₀
    let t₁ : Fin 2 → Set Plane := fun _ ↦ ∅
    (∀ K : Fin 2, (t K, t₁ K) ∈ soulFamilyRhoSigma T₀ 1 γ₀) ∧
      IsSoulPopulation t t₁ := by
  intro t t₁
  have hmem : ∀ K : Fin 2, (t K, t₁ K) ∈ soulFamilyRhoSigma T₀ 1 γ₀ := fun _ ↦
    mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
      ⟨isSoul_iff.mpr ⟨Set.empty_subset _, hT₀, by dsimp only [t, t₁]; simpa using hT₀⟩,
        self_mem_rhoConvexFamily hT₀ 1,
        by dsimp only [t, t₁]; simpa using self_mem_rhoConvexFamily hT₀ 1⟩,
      by dsimp only [t₁]; simpa using hγ₀⟩
  have hsoul_seq : IsSoulSeq t t₁ := isSoulSeq_iff.mpr fun K ↦
    (mem_soulFamilyRho_iff.mp (mem_soulFamilyRhoSigma_iff.mp (hmem K)).1).1
  have hodd : oddMask t₁ = forwardDiff t := by
    funext k; fin_cases k
    · rw [oddMask_of_mod_eq_zero t₁ rfl, forwardDiff_zero (by decide) t]
    · rw [oddMask_of_mod_eq_one t₁ rfl, forwardDiff_of_pos t (by decide)]
      exact Set.sdiff_self.symm
  have heven : evenMask t₁ = backwardDiff t := by
    funext k; fin_cases k
    · rw [evenMask_of_mod_eq_zero t₁ rfl, backwardDiff_of_lt t (by decide)]
      exact Set.sdiff_self.symm
    · rw [evenMask_of_mod_eq_one t₁ rfl, backwardDiff_of_ge t (by decide)]
  refine ⟨hmem, isSoulPopulation_iff.mpr
    ⟨isRegularSoulSeq_iff.mpr ⟨by decide, ⟨1, rfl⟩, hsoul_seq, hodd, heven⟩,
     isConsistentSoulSeq_iff.mpr ⟨hsoul_seq, seqPrec_iff.mpr fun k _ _ ↦ Or.inr (Or.inl ?_)⟩⟩⟩
  have hek : evenMask t₁ k = ∅ := by
    fin_cases k
    · exact evenMask_of_mod_eq_zero t₁ rfl
    · exact evenMask_of_mod_eq_one t₁ rfl
  rw [hek]
  exact areSeparated_empty_left _

private theorem exists_refining_setPopulations_normalized {T₀ : Set Plane}
    (hT₀ : T₀ ∈ compactConvexBodies) (hT₀_sq : T₀ ⊆ unitSquare)
    (hT₀_diam : Metric.diam T₀ ≤ 1) :
    ∃ (M m : ℕ → ℕ) (t : ∀ j : ℕ, Fin (M j) → Set Plane),
      (∀ j, 0 < M j) ∧ (∀ j, 0 < m j) ∧
      (∀ j, IsSetPopulation (t j)) ∧
      seqFullUnion (t 0) = T₀ ∧
      (∀ j, M (j + 1) = M j * m j) ∧
      (∀ (j : ℕ) (K : Fin (M j)),
        t j K = ⋃ (k : Fin (M (j + 1)))
          (_ : K.val * m j ≤ k.val ∧ k.val < (K.val + 1) * m j), t (j + 1) k) ∧
      Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0) := by
  classical
  let γ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 5)
  have hγ_pos : ∀ j : ℕ, 0 < γ j := fun j ↦ by dsimp only [γ]; positivity
  have hγ_mem : ∀ j : ℕ, γ j ∈ Set.Ioo (0 : ℝ) (1 / 4) := fun j ↦ by
    refine ⟨hγ_pos j, ?_⟩
    dsimp only [γ]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  let β : ℕ → ℝ := fun j ↦
    Nat.rec 1 (fun i prev ↦ max (2 * prev) (γ i + 1 / γ i)) j
  have hβ_ge1 : ∀ j : ℕ, 1 ≤ β j := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ i ih =>
      change 1 ≤ max (2 * β i) (γ i + 1 / γ i)
      exact (by linarith : 1 ≤ 2 * β i).trans (le_max_left _ _)
  let StepSpec (j m' : ℕ) (t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) : Prop :=
    IsOffspringOfSouls (soulFamilyRhoSigma T₀ (β j) (γ j))
      (soulFamilyRhoSigma T₀ (β (j + 1)) (γ (j + 1))) m' t' t₁' ∧
    (j % 2 = 0 → ∀ p ∈ soulFamilyRhoSigma T₀ (β j) (γ j), seqDiamX (t' p) ≤ 11 * γ j) ∧
    (j % 2 = 1 → ∀ p ∈ soulFamilyRhoSigma T₀ (β j) (γ j), seqDiamY (t' p) ≤ 11 * γ j)
  have hex_step : ∀ j : ℕ,
      ∃ (m' : ℕ) (t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane),
        StepSpec j m' t' t₁' := by
    intro j
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · obtain ⟨m', _, _, hX⟩ :=
        exists_offspringOfSouls_diamX_le (hβ_ge1 j) (hγ_mem j) (hγ_mem (j + 1))
      obtain ⟨t', t₁', hoff, hdX⟩ := hX T₀ hT₀ hT₀_sq hT₀_diam
      exact ⟨m', t', t₁', hoff, fun _ ↦ hdX, fun h1 ↦ by omega⟩
    · obtain ⟨m', _, _, hY⟩ :=
        exists_offspringOfSouls_diamY_le (hβ_ge1 j) (hγ_mem j) (hγ_mem (j + 1))
      obtain ⟨t', t₁', hoff, hdY⟩ := hY T₀ hT₀ hT₀_sq hT₀_diam
      exact ⟨m', t', t₁', hoff, fun h0 ↦ by omega, fun _ ↦ hdY⟩
  let m : ℕ → ℕ := fun j ↦ Classical.choose (hex_step j)
  let off_t : ∀ j : ℕ, (Set Plane × Set Plane) → Fin (m j) → Set Plane :=
    fun j ↦ Classical.choose (Classical.choose_spec (hex_step j))
  let off_t₁ : ∀ j : ℕ, (Set Plane × Set Plane) → Fin (m j) → Set Plane :=
    fun j ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_step j)))
  have hstep : ∀ j : ℕ, StepSpec j (m j) (off_t j) (off_t₁ j) :=
    fun j ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_step j)))
  have hm_pos : ∀ j : ℕ, 0 < m j := fun j ↦ (isOffspringOfSouls_iff.mp (hstep j).1).1
  let M : ℕ → ℕ := fun j ↦ Nat.rec 2 (fun i prev ↦ prev * m i) j
  have hM_pos : ∀ j : ℕ, 0 < M j := by
    intro j; induction j with
    | zero => exact Nat.zero_lt_two
    | succ i ih => exact Nat.mul_pos ih (hm_pos i)
  let state : ∀ j : ℕ, (Fin (M j) → Set Plane) × (Fin (M j) → Set Plane) := fun j ↦
    Nat.rec (motive := fun i ↦ (Fin (M i) → Set Plane) × (Fin (M i) → Set Plane))
      (fun _ ↦ T₀, fun _ ↦ ∅)
      (fun i prev ↦
        (antiOrder (fun K ↦ off_t i (prev.1 K, prev.2 K)),
         antiOrder (fun K ↦ off_t₁ i (prev.1 K, prev.2 K))))
      j
  let t : ∀ j : ℕ, Fin (M j) → Set Plane := fun j ↦ (state j).1
  let t₁ : ∀ j : ℕ, Fin (M j) → Set Plane := fun j ↦ (state j).2
  have hstate_prop : ∀ j : ℕ,
      (∀ K : Fin (M j), (t j K, t₁ j K) ∈ soulFamilyRhoSigma T₀ (β j) (γ j)) ∧
        IsSoulPopulation (t j) (t₁ j) := by
    intro j; induction j with
    | zero => exact init_soulPopulation hT₀ (hγ_pos 0).le
    | succ i ih =>
      obtain ⟨hmem_next, hpop_next, _⟩ := isSoulPopulation_antiOrder (hstep i).1 ih.2 ih.1
      exact ⟨hmem_next, hpop_next⟩
  have hpop_set : ∀ j : ℕ, IsSetPopulation (t j) := fun j ↦ (hstate_prop j).2.isSetPopulation
  have hblock_seqUnion : ∀ (j : ℕ) (K : Fin (M j)),
      t j K = seqUnion (t (j + 1))
        ⟨K.val * m j, block_start_lt (hm_pos j) K⟩
        ⟨(K.val + 1) * m j - 1, block_end_lt (hm_pos j) K⟩ :=
    fun j K ↦ (isSoulPopulation_antiOrder (hstep j).1 (hstate_prop j).2 (hstate_prop j).1).2.2 K
  have href : ∀ (j : ℕ) (K : Fin (M j)),
      t j K = ⋃ (k : Fin (M (j + 1)))
        (_ : K.val * m j ≤ k.val ∧ k.val < (K.val + 1) * m j), t (j + 1) k := by
    intro j K
    rw [hblock_seqUnion j K]
    ext x
    simp only [mem_seqUnion_iff, Fin.le_def, Set.mem_iUnion, exists_prop]
    have hmul_pos : 0 < (K.val + 1) * m j := Nat.mul_pos (Nat.succ_pos K.val) (hm_pos j)
    refine ⟨fun ⟨i, hlo, hhi, hx⟩ ↦ ⟨i, ⟨hlo, by omega⟩, hx⟩,
      fun ⟨i, ⟨hlo, hhi⟩, hx⟩ ↦ ⟨i, hlo, by omega, hx⟩⟩
  have hchild_sub : ∀ (j : ℕ) (idx : Fin (M (j + 1))),
      ∃ K : Fin (M j), t (j + 1) idx ⊆ t j K := by
    intro j idx
    let K : Fin (M j) := ⟨idx.val / m j, (Nat.div_lt_iff_lt_mul (hm_pos j)).mpr idx.isLt⟩
    refine ⟨K, fun x hx ↦ ?_⟩
    rw [href j K]
    refine Set.mem_iUnion₂.mpr ⟨idx, ?_, hx⟩
    have hlo : K.val * m j ≤ idx.val := by
      dsimp only [K]; rw [Nat.mul_comm]; exact Nat.mul_div_le idx.val (m j)
    have hhi : idx.val < (K.val + 1) * m j := by
      dsimp only [K]
      have h1 := Nat.div_add_mod idx.val (m j)
      have h2 := Nat.mod_lt idx.val (hm_pos j)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (idx.val / m j)]
      omega
    exact ⟨hlo, hhi⟩
  have hbdd_cell : ∀ (j : ℕ) (K : Fin (M j)), Bornology.IsBounded (t j K) := fun j K ↦
    isBounded_of_mem_compactConvexBodies (mem_IsSetPopulation_single (hpop_set j) K)
  have hdiamX_anti : ∀ j : ℕ, seqDiamX (t (j + 1)) ≤ seqDiamX (t j) := fun j ↦ by
    refine (seqDiamX_le_iff (hM_pos (j + 1))).mpr fun idx ↦ ?_
    obtain ⟨K, hsub⟩ := hchild_sub j idx
    exact (diamX_mono hsub (hbdd_cell j K)).trans (diamX_le_seqDiamX (t j) K)
  have hdiamY_anti : ∀ j : ℕ, seqDiamY (t (j + 1)) ≤ seqDiamY (t j) := fun j ↦ by
    refine (seqDiamY_le_iff (hM_pos (j + 1))).mpr fun idx ↦ ?_
    obtain ⟨K, hsub⟩ := hchild_sub j idx
    exact (diamY_mono hsub (hbdd_cell j K)).trans (diamY_le_seqDiamY (t j) K)
  have hchild_entry : ∀ (j : ℕ) (idx : Fin (M (j + 1))),
      ∃ (K : Fin (M j)) (k' : Fin (m j)),
        t (j + 1) idx = off_t j (t j K, t₁ j K) k' := by
    intro j idx
    let K : Fin (M j) := ⟨idx.val / m j, (Nat.div_lt_iff_lt_mul (hm_pos j)).mpr idx.isLt⟩
    let k : Fin (m j) := ⟨idx.val % m j, Nat.mod_lt idx.val (hm_pos j)⟩
    have hidx_eq : idx = ⟨K.val * m j + k.val, mul_add_lt_mul K k⟩ :=
      Fin.ext ((Nat.div_add_mod idx.val (m j)).symm.trans
        (congrArg (· + idx.val % m j) (Nat.mul_comm (m j) (idx.val / m j))))
    have happly : t (j + 1) idx = seqRevIter K.val (off_t j (t j K, t₁ j K)) k := by
      change antiOrder (fun L ↦ off_t j (t j L, t₁ j L)) idx = _
      rw [hidx_eq, antiOrder_block_apply]
    rcases Nat.even_or_odd K.val with hKe | hKo
    · exact ⟨K, k, happly.trans (by rw [seqRevIter_of_even hKe])⟩
    · exact ⟨K, k.rev, happly.trans (by rw [seqRevIter_of_odd hKo, seqRev_apply])⟩
  have hdiamX_even : ∀ j : ℕ, j % 2 = 0 → seqDiamX (t (j + 1)) ≤ 11 * γ j := by
    intro j hj0
    refine (seqDiamX_le_iff (hM_pos (j + 1))).mpr fun idx ↦ ?_
    obtain ⟨K, k', heq⟩ := hchild_entry j idx
    rw [heq]
    exact (diamX_le_seqDiamX _ k').trans ((hstep j).2.1 hj0 _ ((hstate_prop j).1 K))
  have hdiamY_odd : ∀ j : ℕ, j % 2 = 1 → seqDiamY (t (j + 1)) ≤ 11 * γ j := by
    intro j hj1
    refine (seqDiamY_le_iff (hM_pos (j + 1))).mpr fun idx ↦ ?_
    obtain ⟨K, k', heq⟩ := hchild_entry j idx
    rw [heq]
    exact (diamY_le_seqDiamY _ k').trans ((hstep j).2.2 hj1 _ ((hstate_prop j).1 K))
  have hγ_anti : ∀ i : ℕ, γ (i + 1) ≤ γ i := fun i ↦ by
    dsimp only [γ]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hdiam_bound : ∀ i : ℕ, seqDiam (t (i + 2)) ≤ 22 * γ i := by
    intro i
    have hsum := seqDiam_le_add_seqDiamX_seqDiamY (hM_pos (i + 2)) (hbdd_cell (i + 2))
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · have hi1_odd : (i + 1) % 2 = 1 := by omega
      have hX : seqDiamX (t (i + 2)) ≤ 11 * γ i :=
        (hdiamX_anti (i + 1)).trans (hdiamX_even i hi0)
      have hY : seqDiamY (t (i + 2)) ≤ 11 * γ i :=
        (hdiamY_odd (i + 1) hi1_odd).trans (by linarith [hγ_anti i])
      linarith
    · have hi1_even : (i + 1) % 2 = 0 := by omega
      have hX : seqDiamX (t (i + 2)) ≤ 11 * γ i :=
        (hdiamX_even (i + 1) hi1_even).trans (by linarith [hγ_anti i])
      have hY : seqDiamY (t (i + 2)) ≤ 11 * γ i :=
        (hdiamY_anti (i + 1)).trans (hdiamY_odd i hi1)
      linarith
  have hfull0 : seqFullUnion (t 0) = T₀ := by
    ext x
    simp only [mem_seqFullUnion_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨0, hM_pos 0⟩, hx⟩⟩
  refine ⟨M, m, t, hM_pos, hm_pos, hpop_set, hfull0, fun _ ↦ rfl, href, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (22 / ε)
  refine ⟨N₀ + 2, fun j hj ↦ ?_⟩
  let i : ℕ := j - 2
  have hj_eq : j = i + 2 := by dsimp only [i]; omega
  have hi_ge : N₀ ≤ i := by dsimp only [i]; omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqDiam_nonneg (t j)), hj_eq]
  have hi_gt : 22 / ε < (i : ℝ) + 5 := by
    have hle : (N₀ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi_ge
    linarith
  have h22_lt : 22 * γ i < ε := by
    dsimp only [γ]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hε).mp hi_gt
    linarith
  exact (hdiam_bound i).trans_lt h22_lt

/-- Unconditional Fundamental Construction: every $T \in \mathcal{T}$ admits a refining sequence of
set populations $\mathbf{t}(j) \in \mathcal{T}^{M(j)}$ with $\bigcup \mathbf{t}(0) = T$,
$M(j + 1) = M(j) m(j)$, exact block-refinement unions, and $\mathrm{seqDiam}(\mathbf{t}(j)) \to 0$
as $j \to \infty$. -/
theorem exists_refining_setPopulations {T : Set Plane} (hT : T ∈ compactConvexBodies) :
    ∃ (M m : ℕ → ℕ) (t : ∀ j : ℕ, Fin (M j) → Set Plane),
      (∀ j, 0 < M j) ∧ (∀ j, 0 < m j) ∧
      (∀ j, IsSetPopulation (t j)) ∧
      seqFullUnion (t 0) = T ∧
      (∀ j, M (j + 1) = M j * m j) ∧
      (∀ (j : ℕ) (K : Fin (M j)),
        t j K = ⋃ (k : Fin (M (j + 1)))
          (_ : K.val * m j ≤ k.val ∧ k.val < (K.val + 1) * m j), t (j + 1) k) ∧
      Filter.Tendsto (fun j ↦ seqDiam (t j)) Filter.atTop (nhds 0) := by
  obtain ⟨p₀, R, hR_pos, hT₀, hT₀_sq, hT₀_diam, hinv_T⟩ :=
    exists_normalized_compactConvexBody hT
  obtain ⟨M, m, t₀, hM_pos, hm_pos, hpop₀, hfull₀, hM_mul, href₀, hdiam₀⟩ :=
    exists_refining_setPopulations_normalized hT₀ hT₀_sq hT₀_diam
  let φ : Plane → Plane := fun q ↦ p₀ + R • q
  let t : ∀ j : ℕ, Fin (M j) → Set Plane := fun j K ↦ φ '' t₀ j K
  refine ⟨M, m, t, hM_pos, hm_pos,
    fun j ↦ isSetPopulation_affine_image (hpop₀ j) p₀ hR_pos.ne', ?_, hM_mul, ?_, ?_⟩
  · rw [seqFullUnion_def, ← Set.image_iUnion, ← seqFullUnion_def, hfull₀, hinv_T]
  · intro j K
    dsimp only [t]
    rw [href₀ j K, Set.image_iUnion₂]
  · have h_zero : Filter.Tendsto (fun j ↦ R * seqDiam (t₀ j)) Filter.atTop (nhds 0) := by
      simpa using hdiam₀.const_mul R
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
      (fun j ↦ seqDiam_nonneg (t j))
      (fun j ↦ seqDiam_affine_image_le (hM_pos j) (hpop₀ j) p₀ hR_pos)

/-! ### 3. Main existence theorems for the convex Peano curve -/

/-- Every compact convex planar body $T \in \mathcal{T}$ (having nonempty interior) admits a
non-resting convex Peano curve $f : [0, 1] \to \mathbb{R}^2$ filling $T$. -/
theorem exists_nonResting_convexPeanoCurve_of_mem_compactConvexBodies {T : Set Plane}
    (hT : T ∈ compactConvexBodies) :
    ∃ f : Set.Icc (0 : ℝ) 1 → Plane, IsConvexPeanoCurve T f ∧ IsNonResting f := by
  obtain ⟨M, m, t, hM_pos, hm_pos, hpop, hfull, hM_mul, href, hdiam⟩ :=
    exists_refining_setPopulations hT
  exact exists_nonResting_convexPeanoCurve_of_populations hT hM_pos hm_pos hpop hfull hM_mul href
    hdiam

private theorem collinear_of_convex_empty_interior {T : Set Plane} (hconv : Convex ℝ T)
    (h_nint : ¬ (interior T).Nonempty) {p₁ p₂ x : Plane}
    (hp₁ : p₁ ∈ T) (hp₂ : p₂ ∈ T) (hx : x ∈ T) :
    (p₂ 0 - p₁ 0) * (x 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (x 0 - p₁ 0) = 0 := by
  by_contra hdet
  let v : Plane := p₂ - p₁
  let w : Plane := x - p₁
  let det : ℝ := v 0 * w 1 - v 1 * w 0
  have hdet_ne : det ≠ 0 := hdet
  let α : Plane → ℝ := fun q ↦ ((q 0 - p₁ 0) * w 1 - (q 1 - p₁ 1) * w 0) / det
  let β : Plane → ℝ := fun q ↦ (v 0 * (q 1 - p₁ 1) - v 1 * (q 0 - p₁ 0)) / det
  have hα_cont : Continuous α :=
    (((continuous_coord_zero.sub continuous_const).mul continuous_const).sub
      ((continuous_coord_one.sub continuous_const).mul continuous_const)).div_const det
  have hβ_cont : Continuous β :=
    ((continuous_const.mul (continuous_coord_one.sub continuous_const)).sub
      (continuous_const.mul (continuous_coord_zero.sub continuous_const))).div_const det
  let U : Set Plane := { q : Plane | 0 < α q ∧ 0 < β q ∧ α q + β q < 1 }
  have hU_open : IsOpen U :=
    (isOpen_Ioi.preimage hα_cont).inter
      ((isOpen_Ioi.preimage hβ_cont).inter (isOpen_Iio.preimage (hα_cont.add hβ_cont)))
  let q₀ : Plane := p₁ + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w
  have hv0 : v 0 = p₂ 0 - p₁ 0 := rfl
  have hv1 : v 1 = p₂ 1 - p₁ 1 := rfl
  have hw0 : w 0 = x 0 - p₁ 0 := rfl
  have hw1 : w 1 = x 1 - p₁ 1 := rfl
  have hα_q₀ : α q₀ = 1 / 3 := by
    dsimp only [α, q₀]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdet_ne]
    dsimp only [det]; ring
  have hβ_q₀ : β q₀ = 1 / 3 := by
    dsimp only [β, q₀]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdet_ne]
    dsimp only [det]; ring
  have hq₀_U : q₀ ∈ U := by
    change 0 < α q₀ ∧ 0 < β q₀ ∧ α q₀ + β q₀ < 1
    rw [hα_q₀, hβ_q₀]; norm_num
  have hU_sub : U ⊆ T := by
    intro q ⟨hαq, hβq, hsum_lt⟩
    let s : ℝ := α q + β q
    have hs_pos : 0 < s := add_pos hαq hβq
    have hz : (α q / s) • p₂ + (β q / s) • x ∈ T :=
      hconv hp₂ hx (div_nonneg hαq.le hs_pos.le) (div_nonneg hβq.le hs_pos.le)
        (by dsimp only [s]; rw [← add_div, div_self hs_pos.ne'])
    have hcomb : (1 - s) • p₁ + s • ((α q / s) • p₂ + (β q / s) • x) ∈ T :=
      hconv hp₁ hz (by dsimp only [s]; linarith) hs_pos.le (sub_add_cancel 1 s)
    have heq_q : (1 - s) • p₁ + s • ((α q / s) • p₂ + (β q / s) • x) = q := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
        mul_div_cancel₀ _ hs_pos.ne']
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
        dsimp only [s, α, β]
        field_simp [hdet_ne]
        dsimp only [det]
        rw [hv0, hv1, hw0, hw1]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
        dsimp only [s, α, β]
        field_simp [hdet_ne]
        dsimp only [det]
        rw [hv0, hv1, hw0, hw1]; ring
    exact heq_q ▸ hcomb
  exact h_nint ⟨q₀, interior_maximal hU_sub hU_open hq₀_U⟩

/-- Existence of the convex Peano curve: for every nonempty closed bounded convex set
$T \subseteq \mathbb{R}^2$, there exists a convex Peano curve $f : [0, 1] \to \mathbb{R}^2$
filling $T$; moreover, whenever $\mathrm{int}(T) \ne \emptyset$, $f$ is non-resting. -/
theorem exists_convexPeanoCurve {T : Set Plane} (hconv : Convex ℝ T) (hcl : IsClosed T)
    (hbdd : Bornology.IsBounded T) (hne : T.Nonempty) :
    ∃ f : Set.Icc (0 : ℝ) 1 → Plane,
      IsConvexPeanoCurve T f ∧ ((interior T).Nonempty → IsNonResting f) := by
  have hcp : IsCompact T := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl, hbdd⟩
  by_cases hint : (interior T).Nonempty
  · obtain ⟨f, hf, hnr⟩ :=
      exists_nonResting_convexPeanoCurve_of_mem_compactConvexBodies
        (mem_compactConvexBodies_iff.mpr ⟨hcp, hconv, hint⟩)
    exact ⟨f, hf, fun _ ↦ hnr⟩
  · obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hmax⟩ := (hcp.prod hcp).exists_isMaxOn (hne.prod hne)
      (continuous_fst.dist continuous_snd).continuousOn
    rw [isMaxOn_iff] at hmax
    let f : Set.Icc (0 : ℝ) 1 → Plane := fun u ↦ (1 - u.1) • p₁ + u.1 • p₂
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hf_conv : ∀ J : Set (Set.Icc (0 : ℝ) 1), Set.OrdConnected J → Convex ℝ (f '' J) := by
      intro J hJ
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
      let w : Set.Icc (0 : ℝ) 1 :=
        ⟨a * u₁.1 + b * u₂.1, add_nonneg (mul_nonneg ha u₁.2.1) (mul_nonneg hb u₂.2.1),
          by calc a * u₁.1 + b * u₂.1 ≤ a * 1 + b * 1 := by gcongr; exacts [u₁.2.2, u₂.2.2]
               _ = 1 := by linarith⟩
      have hu_min_mem : min u₁ u₂ ∈ J := by
        rcases min_choice u₁ u₂ with h | h <;> rw [h] <;> assumption
      have hu_max_mem : max u₁ u₂ ∈ J := by
        rcases max_choice u₁ u₂ with h | h <;> rw [h] <;> assumption
      have hw_lo : min u₁ u₂ ≤ w := by
        change (min u₁ u₂).1 ≤ w.1
        have hm1 : (min u₁ u₂).1 ≤ u₁.1 := Subtype.coe_le_coe.mpr (min_le_left u₁ u₂)
        have hm2 : (min u₁ u₂).1 ≤ u₂.1 := Subtype.coe_le_coe.mpr (min_le_right u₁ u₂)
        dsimp only [w]
        calc (min u₁ u₂).1 = (a + b) * (min u₁ u₂).1 := by rw [hab, one_mul]
          _ = a * (min u₁ u₂).1 + b * (min u₁ u₂).1 := add_mul a b _
          _ ≤ a * u₁.1 + b * u₂.1 := by gcongr
      have hw_hi : w ≤ max u₁ u₂ := by
        change w.1 ≤ (max u₁ u₂).1
        have hm1 : u₁.1 ≤ (max u₁ u₂).1 := Subtype.coe_le_coe.mpr (le_max_left u₁ u₂)
        have hm2 : u₂.1 ≤ (max u₁ u₂).1 := Subtype.coe_le_coe.mpr (le_max_right u₁ u₂)
        dsimp only [w]
        calc a * u₁.1 + b * u₂.1 ≤ a * (max u₁ u₂).1 + b * (max u₁ u₂).1 := by gcongr
          _ = (a + b) * (max u₁ u₂).1 := (add_mul a b _).symm
          _ = (max u₁ u₂).1 := by rw [hab, one_mul]
      refine ⟨w, hJ.out hu_min_mem hu_max_mem ⟨hw_lo, hw_hi⟩, ?_⟩
      ext i
      simp only [f, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(p₁ i)) * hab
    have hf_range : Set.range f = T := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        exact hconv hp₁ hp₂ (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel 1 u.1)
      · intro x hx
        rcases eq_or_ne p₁ p₂ with rfl | hne_p
        · have hxp₁ : x = p₁ := by
            have hd := hmax (x, p₁) ⟨hx, hp₁⟩
            dsimp only at hd
            rw [dist_self] at hd
            exact dist_le_zero.mp hd
          refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
          simp [f, hxp₁]
        · let v : Plane := p₂ - p₁
          have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm)
          have hv_sq_eq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          have hv_sq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := hv_sq_eq ▸ sq_pos_of_pos hv_pos
          have hcol := collinear_of_convex_empty_interior hconv hint hp₁ hp₂ hx
          have hv0 : v 0 = p₂ 0 - p₁ 0 := rfl
          have hv1 : v 1 = p₂ 1 - p₁ 1 := rfl
          let τ : ℝ := (v 0 * (x 0 - p₁ 0) + v 1 * (x 1 - p₁ 1)) / (v 0 ^ 2 + v 1 ^ 2)
          have hx_line : (1 - τ) • p₁ + τ • p₂ = x := by
            ext i
            fin_cases i
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
              dsimp only [τ]
              rw [hv0, hv1] at hv_sq_pos ⊢
              have hne_sq : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 ≠ 0 := hv_sq_pos.ne'
              field_simp
              linear_combination (p₂ 1 - p₁ 1) * hcol
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
              dsimp only [τ]
              rw [hv0, hv1] at hv_sq_pos ⊢
              have hne_sq : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 ≠ 0 := hv_sq_pos.ne'
              field_simp
              linear_combination -(p₂ 0 - p₁ 0) * hcol
          have hτ0 : 0 ≤ τ := by
            by_contra hlt
            push Not at hlt
            have hx_sub_p₂ : x - p₂ = (τ - 1) • v := by
              rw [← hx_line]; dsimp only [v]; ext i; simp [PiLp.add_apply, PiLp.sub_apply]; ring
            have hd_xp₂ : dist x p₂ = (1 - τ) * ‖v‖ := by
              rw [dist_eq_norm, hx_sub_p₂, norm_smul, Real.norm_eq_abs,
                abs_of_neg (by linarith), neg_sub]
            have hd_p₁p₂ : dist p₁ p₂ = ‖v‖ := by rw [dist_comm, dist_eq_norm]
            have hle := hmax (x, p₂) ⟨hx, hp₂⟩
            dsimp only at hle
            nlinarith
          have hτ1 : τ ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have hx_sub_p₁ : x - p₁ = τ • v := by
              rw [← hx_line]; dsimp only [v]; ext i; simp [PiLp.add_apply, PiLp.sub_apply]; ring
            have hd_xp₁ : dist x p₁ = τ * ‖v‖ := by
              rw [dist_eq_norm, hx_sub_p₁, norm_smul, Real.norm_of_nonneg (by linarith)]
            have hd_p₁p₂ : dist p₁ p₂ = ‖v‖ := by rw [dist_comm, dist_eq_norm]
            have hle := hmax (x, p₁) ⟨hx, hp₁⟩
            dsimp only at hle
            nlinarith
          exact ⟨⟨τ, hτ0, hτ1⟩, hx_line⟩
    exact ⟨f, isConvexPeanoCurve_iff.mpr ⟨hf_cont, hf_range, hf_conv⟩,
      fun h ↦ False.elim (hint h)⟩

/-! ### 4. Clamping extension and convex-set preserving surjections -/

/-- Clamping retraction $\mathrm{clamp}_{[0, 1]} : \mathbb{R} \to [0, 1]$ sending $u$ to
$\max(0, \min(1, u))$. -/
def clamp01 (u : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 u), le_max_left 0 (min 1 u), max_le zero_le_one (min_le_left 1 u)⟩

theorem clamp01_def (u : ℝ) :
    clamp01 u =
      ⟨max 0 (min 1 u), le_max_left 0 (min 1 u), max_le zero_le_one (min_le_left 1 u)⟩ := by rfl

@[simp, grind =] theorem coe_clamp01 (u : ℝ) : (clamp01 u).1 = max 0 (min 1 u) := by rfl

theorem clamp01_of_le_zero {u : ℝ} (hu : u ≤ 0) : clamp01 u = ⟨0, le_rfl, zero_le_one⟩ := by
  ext
  rw [coe_clamp01, min_eq_right (hu.trans zero_le_one), max_eq_left hu]

theorem clamp01_of_mem_Icc (u : Set.Icc (0 : ℝ) 1) : clamp01 u.1 = u := by
  ext
  rw [coe_clamp01, min_eq_right u.2.2, max_eq_right u.2.1]

theorem clamp01_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp01 u = ⟨1, zero_le_one, le_rfl⟩ := by
  ext
  rw [coe_clamp01, min_eq_left hu, max_eq_right zero_le_one]

theorem continuous_clamp01 : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

theorem monotone_clamp01 : Monotone clamp01 := fun _ _ h ↦
  Subtype.coe_le_coe.mp (max_le_max_left 0 (min_le_min_left 1 h))

/-- Extension $g : \mathbb{R} \to \mathbb{R}^2$ of a curve $f : [0, 1] \to \mathbb{R}^2$ by
constant endpoint values $f(0)$ on $(-\infty, 0)$ and $f(1)$ on $(1, \infty)$. -/
def peanoExtend (f : Set.Icc (0 : ℝ) 1 → Plane) (u : ℝ) : Plane :=
  f (clamp01 u)

theorem peanoExtend_def (f : Set.Icc (0 : ℝ) 1 → Plane) :
    peanoExtend f = fun u ↦ f (clamp01 u) := by rfl

@[simp, grind =] theorem peanoExtend_apply (f : Set.Icc (0 : ℝ) 1 → Plane) (u : ℝ) :
    peanoExtend f u = f (clamp01 u) := by rfl

theorem peanoExtend_of_lt_zero (f : Set.Icc (0 : ℝ) 1 → Plane) {u : ℝ} (hu : u < 0) :
    peanoExtend f u = f ⟨0, le_rfl, zero_le_one⟩ := by
  rw [peanoExtend_apply, clamp01_of_le_zero hu.le]

theorem peanoExtend_of_mem_Icc (f : Set.Icc (0 : ℝ) 1 → Plane) (u : Set.Icc (0 : ℝ) 1) :
    peanoExtend f u.1 = f u := by
  rw [peanoExtend_apply, clamp01_of_mem_Icc]

theorem peanoExtend_of_one_lt (f : Set.Icc (0 : ℝ) 1 → Plane) {u : ℝ} (hu : 1 < u) :
    peanoExtend f u = f ⟨1, zero_le_one, le_rfl⟩ := by
  rw [peanoExtend_apply, clamp01_of_one_le hu.le]

private theorem ordConnected_image_clamp01 {S : Set ℝ} (hS : Convex ℝ S) :
    Set.OrdConnected (clamp01 '' S) := by
  refine ⟨?_⟩
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ z ⟨hz_lo, hz_hi⟩
  rcases le_or_gt s₁ s₂ with hs12 | hs21
  · by_cases hzs₁ : z.1 ≤ s₁
    · have hz_le : z.1 ≤ (clamp01 s₁).1 := by
        rw [coe_clamp01]
        exact (le_min z.2.2 hzs₁).trans (le_max_right 0 (min 1 s₁))
      have hz_eq : z = clamp01 s₁ := Subtype.ext (le_antisymm hz_le hz_lo)
      exact hz_eq ▸ ⟨s₁, hs₁, rfl⟩
    · by_cases hs₂z : s₂ ≤ z.1
      · have hhi_le : (clamp01 s₂).1 ≤ z.1 := by
          rw [coe_clamp01]
          exact max_le z.2.1 ((min_le_right 1 s₂).trans hs₂z)
        have hz_eq : z = clamp01 s₂ := Subtype.ext (le_antisymm hz_hi hhi_le)
        exact hz_eq ▸ ⟨s₂, hs₂, rfl⟩
      · push Not at hzs₁ hs₂z
        have hpos : 0 < s₂ - s₁ := by linarith
        let θ : ℝ := (z.1 - s₁) / (s₂ - s₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hz_mem : (1 - θ) • s₁ + θ • s₂ ∈ S :=
          hS hs₁ hs₂ (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
        have hz_comb : (1 - θ) • s₁ + θ • s₂ = z.1 := by
          simp only [smul_eq_mul]; dsimp only [θ]
          have hne : s₂ - s₁ ≠ 0 := hpos.ne'
          field_simp; ring
        exact ⟨z.1, hz_comb ▸ hz_mem, clamp01_of_mem_Icc z⟩
  · have hle : clamp01 s₂ ≤ clamp01 s₁ := monotone_clamp01 hs21.le
    have hz_eq : z = clamp01 s₁ := le_antisymm (hz_hi.trans hle) hz_lo
    exact hz_eq ▸ ⟨s₁, hs₁, rfl⟩

/-- If a real or complex topological vector space $X$ carries a continuous $\mathbb{k}$-linear
functional $\Lambda$ that is non-constant on a convex set $K \subseteq X$, then for every nonempty
compact convex set $T \subseteq \mathbb{R}^2$ there exists a continuous surjection $h : X \to T$
such that $h(K) = T$ and $h(L)$ is convex for every convex subset $L \subseteq K$. -/
theorem exists_continuous_convex_surjection_of_nonconstant_clm
    {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [AddCommGroup X]
    [Module ℝ X] [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X]
    {K : Set X} (hK : Convex ℝ K)
    (hΛ : ∃ Λ : X →L[𝕜] 𝕜, ∃ x₁ ∈ K, ∃ x₂ ∈ K, Λ x₁ ≠ Λ x₂)
    {T : Set Plane} (hT_cp : IsCompact T) (hT_cv : Convex ℝ T) (hT_ne : T.Nonempty) :
    ∃ h : X → Plane,
      Continuous h ∧ Set.range h = T ∧ h '' K = T ∧
      ∀ L ⊆ K, Convex ℝ L → Convex ℝ (h '' L) := by
  obtain ⟨Λ, x₁, hx₁, x₂, hx₂, hne_Λ⟩ := hΛ
  obtain ⟨f, hf, _⟩ := exists_convexPeanoCurve hT_cv hT_cp.isClosed hT_cp.isBounded hT_ne
  rcases isConvexPeanoCurve_iff.mp hf with ⟨hf_cont, hf_range, hf_conv⟩
  let d : 𝕜 := Λ x₂ - Λ x₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne_Λ.symm
  let φ : X → ℝ := fun x ↦ RCLike.re (d⁻¹ * (Λ x - Λ x₁))
  have hφ_cont : Continuous φ :=
    RCLike.continuous_re.comp (continuous_const.mul (Λ.continuous.sub continuous_const))
  have hφ_x₁ : φ x₁ = 0 := by simp [φ]
  have hφ_x₂ : φ x₂ = 1 := by
    dsimp only [φ]
    rw [show Λ x₂ - Λ x₁ = d from rfl, inv_mul_cancel₀ hd_ne, RCLike.one_re]
  have hΛ_smul : ∀ (r : ℝ) (y : X), Λ (r • y) = r • Λ y := fun r y ↦ by
    conv_lhs => rw [← one_smul 𝕜 y]
    rw [← smul_assoc, Λ.map_smul, smul_assoc, one_smul]
  have hφ_affine : ∀ (y₁ y₂ : X) (a b : ℝ), a + b = 1 →
      φ (a • y₁ + b • y₂) = a * φ y₁ + b * φ y₂ := by
    intro y₁ y₂ a b hab
    have hsub : Λ (a • y₁ + b • y₂) - Λ x₁ = a • (Λ y₁ - Λ x₁) + b • (Λ y₂ - Λ x₁) := by
      rw [Λ.map_add, hΛ_smul, hΛ_smul]
      calc a • Λ y₁ + b • Λ y₂ - Λ x₁ = a • Λ y₁ + b • Λ y₂ - (a + b) • Λ x₁ := by
            rw [hab, one_smul]
        _ = a • (Λ y₁ - Λ x₁) + b • (Λ y₂ - Λ x₁) := by rw [add_smul, smul_sub, smul_sub]; abel
    dsimp only [φ]
    rw [hsub, mul_add, mul_smul_comm, mul_smul_comm, map_add, RCLike.smul_re, RCLike.smul_re]
  let h : X → Plane := fun x ↦ peanoExtend f (φ x)
  have hh_cont : Continuous h := hf_cont.comp (continuous_clamp01.comp hφ_cont)
  have hh_range_sub : Set.range h ⊆ T := by
    rintro _ ⟨x, rfl⟩
    rw [← hf_range]
    exact ⟨clamp01 (φ x), rfl⟩
  have hT_sub_imgK : T ⊆ h '' K := by
    rw [← hf_range]
    rintro _ ⟨u, rfl⟩
    let x_u : X := (1 - u.1) • x₁ + u.1 • x₂
    have hxu_K : x_u ∈ K := hK hx₁ hx₂ (sub_nonneg.mpr u.2.2) u.2.1 (sub_add_cancel 1 u.1)
    have hφ_xu : φ x_u = u.1 := by
      rw [hφ_affine x₁ x₂ (1 - u.1) u.1 (sub_add_cancel 1 u.1), hφ_x₁, hφ_x₂]; ring
    refine ⟨x_u, hxu_K, ?_⟩
    dsimp only [h]
    rw [hφ_xu, peanoExtend_of_mem_Icc]
  have hh_imgK : h '' K = T :=
    Set.Subset.antisymm ((Set.image_subset_range h K).trans hh_range_sub) hT_sub_imgK
  have hh_range : Set.range h = T :=
    Set.Subset.antisymm hh_range_sub (hT_sub_imgK.trans (Set.image_subset_range h K))
  refine ⟨h, hh_cont, hh_range, hh_imgK, fun L _ hL_cv ↦ ?_⟩
  have hφL_cv : Convex ℝ (φ '' L) := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    exact ⟨a • y₁ + b • y₂, hL_cv hy₁ hy₂ ha hb hab,
      by simpa only [smul_eq_mul] using hφ_affine y₁ y₂ a b hab⟩
  have himg_eq : h '' L = f '' (clamp01 '' (φ '' L)) := by
    ext p; simp [h, peanoExtend_apply]
  rw [himg_eq]
  exact hf_conv _ (ordConnected_image_clamp01 hφL_cv)

/-! ### 5. Concrete unconditional witnesses on the unit square, unit disc, and complex plane -/

/-- The closed square $[-1, 1]^2$ belongs to $\mathcal{T}$ (`compactConvexBodies`). -/
theorem unitSquare_mem_compactConvexBodies : unitSquare ∈ compactConvexBodies := by
  have hcl : IsClosed unitSquare := by
    rw [unitSquare_def]
    exact (isClosed_Icc.preimage continuous_coord_zero).inter
      (isClosed_Icc.preimage continuous_coord_one)
  have hbdd : Bornology.IsBounded unitSquare := by
    refine Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2).subset fun p hp ↦ ?_
    rcases mem_unitSquare_iff.mp hp with ⟨hp0, hp1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg p) (by norm_num)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hp0.1, hp0.2, hp1.1, hp1.2]
  have hcv : Convex ℝ unitSquare := by
    intro p hp q hq a b ha hb hab
    rcases mem_unitSquare_iff.mp hp with ⟨hp0, hp1⟩
    rcases mem_unitSquare_iff.mp hq with ⟨hq0, hq1⟩
    refine mem_unitSquare_iff.mpr ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hp0.1, hq0.1], by nlinarith [hp0.2, hq0.2]⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hp1.1, hq1.1], by nlinarith [hp1.2, hq1.2]⟩
  have hball_sub : Metric.ball (0 : Plane) (1 / 2) ⊆ unitSquare := fun p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hp
    exact mem_unitSquare_iff.mpr
      ⟨abs_le.mp ((abs_coord_zero_le_norm p).trans (hp.le.trans (by norm_num))),
       abs_le.mp ((abs_coord_one_le_norm p).trans (hp.le.trans (by norm_num)))⟩
  have hint : (interior unitSquare).Nonempty :=
    ⟨0, interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
  exact mem_compactConvexBodies_iff.mpr
    ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl, hbdd⟩, hcv, hint⟩

/-- Concrete unconditional existence of a non-resting convex Peano curve filling $[-1, 1]^2$. -/
theorem exists_nonResting_convexPeanoCurve_unitSquare :
    ∃ f : Set.Icc (0 : ℝ) 1 → Plane, IsConvexPeanoCurve unitSquare f ∧ IsNonResting f :=
  exists_nonResting_convexPeanoCurve_of_mem_compactConvexBodies unitSquare_mem_compactConvexBodies

/-- Concrete unconditional existence of a non-resting convex Peano curve filling the closed unit
disc $\overline{B}(0, 1) \subseteq \mathbb{R}^2$. -/
theorem exists_nonResting_convexPeanoCurve_unitDisc :
    ∃ f : Set.Icc (0 : ℝ) 1 → Plane,
      IsConvexPeanoCurve (Metric.closedBall 0 1) f ∧ IsNonResting f :=
  exists_nonResting_convexPeanoCurve_of_mem_compactConvexBodies
    (closedBall_mem_compactConvexBodies 0 zero_lt_one)

/-- Concrete complex instantiation contrasting convex mappings with affine mappings: there exists a
continuous surjection $h : \mathbb{C} \to [-1, 1]^2$ mapping the closed unit disc
$\overline{B}(0, 1) \subseteq \mathbb{C}$ onto $[-1, 1]^2$ and mapping every convex subset of
$\overline{B}(0, 1)$ onto a convex set, while $h$ is not equal to any real-affine map
$\mathbb{C} \to^{\mathrm{aff}}_{\mathbb{R}} \mathbb{R}^2$. -/
theorem exists_nonAffine_continuous_convex_surjection_complex :
    ∃ h : ℂ → Plane,
      Continuous h ∧
      Set.range h = unitSquare ∧
      h '' Metric.closedBall (0 : ℂ) 1 = unitSquare ∧
      (∀ L ⊆ Metric.closedBall (0 : ℂ) 1, Convex ℝ L → Convex ℝ (h '' L)) ∧
      ¬ ∃ A : ℂ →ᵃ[ℝ] Plane, h = A := by
  have hK_cv : Convex ℝ (Metric.closedBall (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂ ⊢
    calc ‖a • z₁ + b • z₂‖ ≤ ‖a • z₁‖ + ‖b • z₂‖ := norm_add_le _ _
      _ = a * ‖z₁‖ + b * ‖z₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have h1_mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_one]
  rcases mem_compactConvexBodies_iff.mp unitSquare_mem_compactConvexBodies with
    ⟨hsq_cp, hsq_cv, hsq_int⟩
  obtain ⟨h, hh_cont, hh_range, hh_img, hh_conv⟩ :=
    exists_continuous_convex_surjection_of_nonconstant_clm hK_cv
      ⟨ContinuousLinearMap.id ℂ ℂ, 0, h0_mem, 1, h1_mem, zero_ne_one⟩
      hsq_cp hsq_cv (hsq_int.mono interior_subset)
  refine ⟨h, hh_cont, hh_range, hh_img, hh_conv, ?_⟩
  rintro ⟨A, rfl⟩
  have hp0 : pt 0 0 ∈ Set.range (A : ℂ → Plane) :=
    hh_range.symm ▸ mem_unitSquare_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hp1 : pt 1 0 ∈ Set.range (A : ℂ → Plane) :=
    hh_range.symm ▸ mem_unitSquare_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨z₀, hz₀⟩ := hp0
  obtain ⟨z₁, hz₁⟩ := hp1
  let z₃ : ℂ := AffineMap.lineMap z₀ z₁ (3 : ℝ)
  have hz₃_mem : A z₃ ∈ unitSquare := hh_range ▸ ⟨z₃, rfl⟩
  have hz₃_val : A z₃ 0 = 3 := by
    dsimp only [z₃]
    rw [A.apply_lineMap, hz₀, hz₁, AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
    norm_num
  have hz₃_le1 : A z₃ 0 ≤ 1 := (mem_unitSquare_iff.mp hz₃_mem).1.2
  linarith

end Papers.arxiv_2407_03016
