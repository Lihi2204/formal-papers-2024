module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.SectorGeom

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Join

/-!
# Boundary Intersection Bound for Overlap-Greedy Islands (Section 3.1)

Formalizes **Lemma `lemma:greedy-island-intersection-bound`** (`main.tex:508-510`): for any two
islands `I_i, I_j` (`i < j`, both of cardinality `≥ 3`) chosen by overlap-greedy on a general-
position colored planar point set `S`, the boundary intersection `∂CH(I_i) ∩ ∂CH(I_j)` is finite
and has cardinality at most `2 * Opt_P`.

## Main results

* `Papers.arxiv_2402_13340.greedy_island_boundary_intersections_le`: **Lemma
  `lemma:greedy-island-intersection-bound`** (`main.tex:508-510`).
-/

public section

namespace Papers.arxiv_2402_13340

private lemma det2_self''' (a : Point) : det2 a a = 0 := by
  simp [det2_apply]; ring

private lemma det2_add_right''' (a b c : Point) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2_apply]; ring

private lemma det2_smul_right''' (t : ℝ) (a b : Point) : det2 a (t • b) = t * det2 a b := by
  simp [det2_apply]; ring


private lemma card_hit_edges_le_optPartition {α : Type*}
    {S : Finset Point} {col : Point → α}
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L)
    {i j : ℕ} (hi : i < L.length) (hij : i < j) (hj : j < L.length)
    (hIi_isl : IsMonochromaticIsland S col L[i])
    (hIj_isl : IsMonochromaticIsland S col L[j])
    {b : ℕ} (hb3 : 3 ≤ b) {q : Fin b → Point} (hq_cyc : IsCyclicConvexOrder q)
    (hq_in : ∀ s : Fin b, q s ∈ L[j])
    (hQ_eq : convexHull ℝ (L[j] : Set Point) = convexHull ℝ (Set.range q))
    (hq_not_cov : ∀ s : Fin b, q s ∉ coveredBefore L j)
    (hq_not_P : ∀ s : Fin b, q s ∉ convexHull ℝ (L[i] : Set Point))
    {c : ℕ} (hc2 : 2 ≤ c) (r : Fin c ↪o Fin b)
    {O : Point} (hO_intP : O ∈ interior (convexHull ℝ (L[i] : Set Point)))
    (hO_intQ : O ∈ interior (convexHull ℝ (L[j] : Set Point)))
    {pstar : Fin c → Point} (hpstar_in : ∀ ℓ : Fin c, pstar ℓ ∈ L[i])
    (hpstar_neg : ∀ ℓ : Fin c, det2 (q (finNext (r ℓ)) - q (r ℓ)) (pstar ℓ - q (r ℓ)) < 0)
    (hf_P_ge : ∀ (ℓ : Fin c) {x : Point}, x ∈ convexHull ℝ (L[i] : Set Point) →
      det2 (q (finNext (r ℓ)) - q (r ℓ)) (pstar ℓ - q (r ℓ)) ≤
        det2 (q (finNext (r ℓ)) - q (r ℓ)) (x - q (r ℓ)))
    (hray_loc : ∀ (ℓ : Fin c) {x : Point}, x ∈ convexHull ℝ (L[i] : Set Point) →
      det2 (q (finNext (r ℓ)) - q (r ℓ)) (x - q (r ℓ)) < 0 →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        (1 - lam) • O + lam • x = (1 - t) • q (r ℓ) + t • q (finNext (r ℓ)))
    (hpstar_ne_O : ∀ ℓ : Fin c, pstar ℓ ≠ O)
    (hpstar_pos_other : ∀ {ℓ m : Fin c}, m ≠ ℓ →
      0 < det2 (q (finNext (r ℓ)) - q (r ℓ)) (pstar m - q (r ℓ))) :
    c ≤ optPartition S col := by
  classical
  set I_i := L[i]
  set I_j := L[j]
  set P : Set Point := convexHull ℝ (I_i : Set Point)
  set Q : Set Point := convexHull ℝ (I_j : Set Point)
  have hO_P : O ∈ P := interior_subset hO_intP
  let f (ℓ : Fin c) (x : Point) : ℝ := det2 (q (finNext (r ℓ)) - q (r ℓ)) (x - q (r ℓ))
  have hf_aff : ∀ (ℓ : Fin c) (u v : ℝ) (x y : Point), u + v = 1 →
      f ℓ (u • x + v • y) = u * f ℓ x + v * f ℓ y := fun ℓ u v x y huv ↦ by
    simp only [f, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      ((q (finNext (r ℓ)) 0 - q (r ℓ) 0) * (q (r ℓ) 1) -
        (q (finNext (r ℓ)) 1 - q (r ℓ) 1) * (q (r ℓ) 0)) * huv
  have hf_O_pos : ∀ ℓ : Fin c, 0 < f ℓ O := fun ℓ ↦
    (hq_cyc.mem_interior_convexHull_iff hb3).mp (hQ_eq ▸ hO_intQ) (r ℓ)
  have hf_Q_nonneg : ∀ (ℓ : Fin c) {x : Point}, x ∈ Q → 0 ≤ f ℓ x := fun ℓ x hx ↦
    (hq_cyc.mem_convexHull_iff hb3).mp (hQ_eq ▸ hx) (r ℓ)
  have hc0 : 0 < c := by omega
  let idx0 : Fin c := ⟨0, hc0⟩
  let idx1 : Fin c := ⟨1, by omega⟩
  -- Step 4: Rotate so `pstar 0 - O` lies on the negative real axis (`arg = π`), and apply
  -- `polygon_boundary_rot_arg_strictMono`.
  let u0 : ℂ := - toComplex (pstar idx0 - O)
  have hu0_ne : u0 ≠ 0 := neg_ne_zero.mpr (mt (toComplex_eq_zero_iff _).mp
    (sub_ne_zero.mpr (hpstar_ne_O idx0)))
  let ζ : ℂ := (u0 / (‖u0‖ : ℂ))⁻¹
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_inv, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hu0_ne), div_self (norm_pos_iff.mpr hu0_ne).ne', inv_one]
  let φ (x : Point) : ℝ := (toComplex (rotPt ζ (x - O))).arg
  have hφ_p0 : φ (pstar idx0) = Real.pi := by
    simp only [φ, toComplex_rotPt]
    have hmul : ζ * toComplex (pstar idx0 - O) = (- ‖u0‖ : ℂ) := by
      have hto : toComplex (pstar idx0 - O) = -u0 := by simp [u0]
      rw [hto]; dsimp only [ζ]
      have hn : (‖u0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hu0_ne).ne'
      field_simp [hu0_ne, hn]
    rw [hmul, ← Complex.ofReal_neg,
      Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (norm_pos_iff.mpr hu0_ne))]
  have hφ_ray : ∀ {x z : Point} {lam : ℝ}, 0 < lam → z - O = lam • (x - O) → φ z = φ x := by
    intro x z lam hlam hEq
    simp only [φ, hEq, toComplex_rotPt]
    have h1 : toComplex (lam • (x - O)) = (lam : ℂ) * toComplex (x - O) := by
      apply Complex.ext <;> simp
    rw [h1, mul_left_comm, Complex.arg_real_mul _ hlam]
  obtain ⟨t₀, ⟨ht0_0, ht0_1⟩, lam₀, hlam0_0, _, hz0_eq⟩ :=
    hray_loc idx0 (subset_convexHull ℝ _ (hpstar_in idx0))
      (hpstar_neg idx0)
  have hz0_ray : ((1 - t₀) • q (r idx0) + t₀ • q (finNext (r idx0))) - O =
      lam₀ • (pstar idx0 - O) := by
    rw [← hz0_eq]; ext k; fin_cases k <;> (simp; ring)
  obtain ⟨hγQ_not_z0, hφ_mono⟩ := polygon_boundary_rot_arg_strictMono hb3 hq_cyc (hQ_eq ▸ hO_intQ)
    (hpstar_ne_O idx0) ht0_0 ht0_1 hlam0_0 hz0_ray hζ_norm hφ_p0
  let γQ := polyWalk hb3 q (r idx0)
  -- Step 5: Order `pstar ℓ` and `q_out ℓ = q (finNext (r ℓ))` along `γQ`.
  have hr_ge : ∀ ℓ : Fin c, (r idx0).val ≤ (r ℓ).val := fun ℓ ↦
    Fin.le_def.mp (r.monotone (Fin.le_def.mpr (Nat.zero_le _)))
  have hqShift_r : ∀ ℓ : Fin c,
      polyShift hb3 q (r idx0) ((r ℓ).val - (r idx0).val) = q (r ℓ) :=
        fun ℓ ↦ by
    rw [polyShift_eq]; congr 1; ext; dsimp only
    rw [Nat.add_sub_of_le (hr_ge ℓ), Nat.mod_eq_of_lt (r ℓ).isLt]
  have hqShift_r_next : ∀ ℓ : Fin c,
      polyShift hb3 q (r idx0) ((r ℓ).val - (r idx0).val + 1) =
        q (finNext (r ℓ)) := fun ℓ ↦ by
    rw [polyShift_eq]; congr 1; ext; dsimp only [finNext_eq]
    rw [← add_assoc, Nat.add_sub_of_le (hr_ge ℓ)]
  have hpstar_φ_eq : ∀ ℓ : Fin c, 0 < ℓ.val →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        φ (pstar ℓ) = φ (γQ (((r ℓ).val - (r idx0).val : ℕ) + t)) := by
    intro ℓ _
    obtain ⟨t, ht, lam, hlam0, _, hz_eq⟩ :=
      hray_loc ℓ (subset_convexHull ℝ _ (hpstar_in ℓ)) (hpstar_neg ℓ)
    refine ⟨t, ht, ?_⟩
    have hγ := polyWalk_edge hb3 q (r idx0)
      ((r ℓ).val - (r idx0).val) ht.1.le ht.2.le
    rw [hqShift_r ℓ, hqShift_r_next ℓ] at hγ
    have hsub : γQ (((r ℓ).val - (r idx0).val : ℕ) + t) - O = lam • (pstar ℓ - O) := by
      change polyWalk hb3 q (r idx0) _ - O = _
      rw [hγ, ← hz_eq]; ext k; fin_cases k <;> (simp; ring)
    exact (hφ_ray hlam0 hsub).symm
  let q_out (ℓ : Fin c) : Point := q (finNext (r ℓ))
  have hq_out_ne_O : ∀ ℓ : Fin c, q_out ℓ ≠ O := fun ℓ h ↦
    hq_not_P (finNext (r ℓ)) (show q_out ℓ ∈ P by rw [h]; exact hO_P)
  have hφ_pstar_lt_pi : ∀ ℓ : Fin c, 0 < ℓ.val → φ (pstar ℓ) < Real.pi := by
    intro ℓ hℓ0
    obtain ⟨t, ht, hφ_eq⟩ := hpstar_φ_eq ℓ hℓ0
    rw [hφ_eq]
    have hgt0 : 1 ≤ (r ℓ).val - (r idx0).val :=
      Nat.sub_pos_of_lt (Fin.lt_def.mp (r.strictMono (Fin.lt_def.mpr hℓ0)))
    have hlt_b : (r ℓ).val - (r idx0).val + 1 ≤ b :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (r ℓ).isLt)
    let u : ℝ := (((r ℓ).val - (r idx0).val : ℕ) : ℝ) + t
    have hu_lo : t₀ < u := by
      have h1 : (1 : ℝ) ≤ (((r ℓ).val - (r idx0).val : ℕ) : ℝ) := by exact_mod_cast hgt0
      dsimp only [u]; linarith only [h1, ht0_1, ht.1]
    have hu_hi : u < t₀ + (b : ℝ) := by
      have h1 : (((r ℓ).val - (r idx0).val : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
        exact_mod_cast hlt_b
      dsimp only [u]; linarith only [h1, ht0_0, ht.2]
    have hγu_ne_O : γQ u ≠ O := by
      intro h0
      have hγ := polyWalk_edge hb3 q (r idx0)
        ((r ℓ).val - (r idx0).val) ht.1.le ht.2.le
      rw [hqShift_r ℓ, hqShift_r_next ℓ] at hγ
      have hf0 : f ℓ (γQ u) = 0 := by
        simp only [f]; change det2 _ (polyWalk hb3 q (r idx0) _ - _) = 0
        rw [hγ]
        have hrew : (1 - t) • q (r ℓ) + t • q (finNext (r ℓ)) - q (r ℓ) =
            t • (q (finNext (r ℓ)) - q (r ℓ)) := by ext k; fin_cases k <;> (simp; ring)
        rw [hrew, det2_smul_right''', det2_self''', mul_zero]
      rw [h0] at hf0; exact absurd hf0 (ne_of_gt (hf_O_pos ℓ))
    exact lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦
      hγQ_not_z0 hu_lo hu_hi
        (onPosRay_of_rot_arg_eq_pi hζ_norm (hpstar_ne_O idx0) hγu_ne_O hφ_p0 hpi)
  have hr_step : ∀ {u v : Fin c}, u < v →
      (r u).val - (r idx0).val + 1 ≤ (r v).val - (r idx0).val := fun {u v} huv ↦
    Nat.succ_le_of_lt (Nat.sub_lt_sub_right (hr_ge u) (Fin.lt_def.mp (r.strictMono huv)))
  have hr_pos : ∀ {u : Fin c}, 0 < u.val → 1 ≤ (r u).val - (r idx0).val := fun {u} hu ↦
    Nat.sub_pos_of_lt (Fin.lt_def.mp (r.strictMono (Fin.lt_def.mpr hu)))
  have hr_ub : ∀ (u : Fin c), (r u).val - (r idx0).val + 1 ≤ b := fun u ↦
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (r u).isLt)
  have hφ_pstar_mono : ∀ {ℓ₁ ℓ₂ : Fin c}, 0 < ℓ₁.val → ℓ₁ < ℓ₂ → φ (pstar ℓ₁) < φ (pstar ℓ₂) := by
    intro ℓ₁ ℓ₂ h1pos h12
    obtain ⟨t₁, ht₁, hφ₁⟩ := hpstar_φ_eq ℓ₁ h1pos
    obtain ⟨t₂, ht₂, hφ₂⟩ := hpstar_φ_eq ℓ₂ (lt_trans h1pos (Fin.lt_def.mp h12))
    rw [hφ₁, hφ₂]
    have hd1 : 1 ≤ (r ℓ₁).val - (r idx0).val := hr_pos h1pos
    have hd12 : (r ℓ₁).val - (r idx0).val + 1 ≤ (r ℓ₂).val - (r idx0).val :=
      hr_step h12
    have hd2b : (r ℓ₂).val - (r idx0).val + 1 ≤ b := hr_ub ℓ₂
    apply hφ_mono
    · have h1 : (1 : ℝ) ≤ (((r ℓ₁).val - (r idx0).val : ℕ) : ℝ) := by exact_mod_cast hd1
      linarith only [h1, ht0_1, ht₁.1]
    · have h1 : (((r ℓ₁).val - (r idx0).val : ℕ) : ℝ) + 1 ≤
          (((r ℓ₂).val - (r idx0).val : ℕ) : ℝ) := by exact_mod_cast hd12
      linarith only [h1, ht₁.2, ht₂.1]
    · have h1 : (((r ℓ₂).val - (r idx0).val : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
        exact_mod_cast hd2b
      linarith only [h1, ht0_0, ht₂.2]
  have hq_out_sector : ∀ ℓ : Fin c, InOpenSector O (pstar ℓ) (pstar (finNext ℓ)) (q_out ℓ) := by
    intro ℓ
    rw [inOpenSector_rotPt_iff hζ_norm]
    have hq_γ : q_out ℓ = γQ (((r ℓ).val - (r idx0).val + 1 : ℕ) : ℝ) := by
      have h1 := polyWalk_edge hb3 q (r idx0)
        ((r ℓ).val - (r idx0).val + 1) le_rfl (by norm_num)
      simp only [add_zero, sub_zero, one_smul, zero_smul] at h1
      change q (finNext (r ℓ)) = polyWalk hb3 q (r idx0) _
      rw [h1, hqShift_r_next ℓ]
    by_cases h0 : ℓ.val = 0
    · have hℓ0 : ℓ = idx0 := Fin.ext h0
      have hnext0 : finNext ℓ = idx1 := by
        ext; simp [finNext_eq, idx1, h0, Nat.mod_eq_of_lt hc2]
      rw [hnext0, hℓ0]
      rw [inOpenSector_iff_arg_lt_of_pi (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
        (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _)) (rotPt_sub_ne_zero hζ_norm (hq_out_ne_O _))
        (by simpa [φ] using hφ_p0) (by simpa [φ] using hφ_pstar_lt_pi idx1 Nat.one_pos)]
      simp only [sub_zero]
      change φ (q_out idx0) < φ (pstar idx1)
      obtain ⟨t₁, ht₁, hφ₁⟩ := hpstar_φ_eq idx1 Nat.one_pos
      rw [← hℓ0, hq_γ, hφ₁]
      have hd1 : 1 ≤ (r idx1).val - (r idx0).val :=
        hr_pos (u := idx1) Nat.one_pos
      have hd1b : (r idx1).val - (r idx0).val + 1 ≤ b := hr_ub idx1
      apply hφ_mono
      · simp only [hℓ0, Nat.sub_self, zero_add, Nat.cast_one]; linarith only [ht0_1]
      · simp only [hℓ0, Nat.sub_self, zero_add, Nat.cast_one]
        have h1 : (1 : ℝ) ≤ (((r idx1).val - (r idx0).val : ℕ) : ℝ) := by
          exact_mod_cast hd1
        linarith only [h1, ht₁.1]
      · have h1 : (((r idx1).val - (r idx0).val : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
          exact_mod_cast hd1b
        linarith only [h1, ht0_0, ht₁.2]
    · have hℓ_pos : 0 < ℓ.val := Nat.pos_of_ne_zero h0
      by_cases hlast : ℓ.val + 1 < c
      · have hnext : finNext ℓ = ⟨ℓ.val + 1, hlast⟩ := by
          ext; simp [finNext_eq, Nat.mod_eq_of_lt hlast]
        rw [hnext]
        have harg_lt : φ (pstar ℓ) < φ (pstar ⟨ℓ.val + 1, hlast⟩) :=
          hφ_pstar_mono hℓ_pos (Fin.lt_def.mpr (by simp))
        rw [inOpenSector_iff_arg_between (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
          (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _)) (rotPt_sub_ne_zero hζ_norm (hq_out_ne_O _))
          (by simpa [φ] using harg_lt)]
        simp only [sub_zero]
        change φ (pstar ℓ) < φ (q_out ℓ) ∧ φ (q_out ℓ) < φ (pstar ⟨ℓ.val + 1, hlast⟩)
        obtain ⟨t₁, ht₁, hφ₁⟩ := hpstar_φ_eq ℓ hℓ_pos
        obtain ⟨t₂, ht₂, hφ₂⟩ := hpstar_φ_eq ⟨ℓ.val + 1, hlast⟩ (by simp)
        rw [hq_γ, hφ₁, hφ₂]
        have hd1 : 1 ≤ (r ℓ).val - (r idx0).val := hr_pos hℓ_pos
        have hd12 : (r ℓ).val - (r idx0).val + 1 ≤
            (r ⟨ℓ.val + 1, hlast⟩).val - (r idx0).val :=
          hr_step (Fin.lt_def.mpr (by simp))
        have hd2b : (r ⟨ℓ.val + 1, hlast⟩).val - (r idx0).val + 1 ≤ b :=
          hr_ub ⟨ℓ.val + 1, hlast⟩
        have hd1b : (r ℓ).val - (r idx0).val + 1 ≤ b := hr_ub ℓ
        constructor
        · apply hφ_mono
          · have h1 : (1 : ℝ) ≤ (((r ℓ).val - (r idx0).val : ℕ) : ℝ) := by
              exact_mod_cast hd1
            linarith only [h1, ht0_1, ht₁.1]
          · push_cast; linarith only [ht₁.2]
          · have h1 : (((r ℓ).val - (r idx0).val + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
              exact_mod_cast hd1b
            linarith only [h1, ht0_0]
        · apply hφ_mono
          · have h1 : (2 : ℝ) ≤ (((r ℓ).val - (r idx0).val + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.add_le_add_right hd1 1
            linarith only [h1, ht0_1]
          · have h1 : (((r ℓ).val - (r idx0).val + 1 : ℕ) : ℝ) ≤
                (((r ⟨ℓ.val + 1, hlast⟩).val - (r idx0).val : ℕ) : ℝ) := by
              exact_mod_cast hd12
            linarith only [h1, ht₂.1]
          · have h1 : (((r ⟨ℓ.val + 1, hlast⟩).val - (r idx0).val : ℕ) : ℝ) + 1 ≤
                (b : ℝ) := by exact_mod_cast hd2b
            linarith only [h1, ht0_0, ht₂.2]
      · have hnext : finNext ℓ = idx0 := by
          ext; simp [finNext_eq, idx0, show ℓ.val + 1 = c by have := ℓ.isLt; omega]
        rw [hnext]
        have harg_lt : φ (pstar ℓ) < φ (pstar idx0) := by
          rw [hφ_p0]; exact hφ_pstar_lt_pi ℓ hℓ_pos
        rw [inOpenSector_iff_arg_between (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
          (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _)) (rotPt_sub_ne_zero hζ_norm (hq_out_ne_O _))
          (by simpa [φ] using harg_lt)]
        simp only [sub_zero]
        change φ (pstar ℓ) < φ (q_out ℓ) ∧ φ (q_out ℓ) < φ (pstar idx0)
        obtain ⟨t₁, ht₁, hφ₁⟩ := hpstar_φ_eq ℓ hℓ_pos
        have hd1 : 1 ≤ (r ℓ).val - (r idx0).val :=
          Nat.sub_pos_of_lt (Fin.lt_def.mp (r.strictMono (Fin.lt_def.mpr hℓ_pos)))
        have hd1b : (r ℓ).val - (r idx0).val + 1 ≤ b :=
          Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (r ℓ).isLt)
        constructor
        · rw [hq_γ, hφ₁]
          apply hφ_mono
          · have h1 : (1 : ℝ) ≤ (((r ℓ).val - (r idx0).val : ℕ) : ℝ) := by
              exact_mod_cast hd1
            linarith only [h1, ht0_1, ht₁.1]
          · push_cast; linarith only [ht₁.2]
          · have h1 : (((r ℓ).val - (r idx0).val + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
              exact_mod_cast hd1b
            linarith only [h1, ht0_0]
        · rw [hφ_p0, hq_γ]
          let u : ℝ := (((r ℓ).val - (r idx0).val + 1 : ℕ) : ℝ)
          have hu_lo : t₀ < u := by
            have h1 : (2 : ℝ) ≤ u := by dsimp only [u]; exact_mod_cast Nat.add_le_add_right hd1 1
            linarith only [h1, ht0_1]
          have hu_hi : u < t₀ + (b : ℝ) := by
            have h1 : u ≤ (b : ℝ) := by dsimp only [u]; exact_mod_cast hd1b
            linarith only [h1, ht0_0]
          have hγu_ne : polyWalk hb3 q (r idx0) u ≠ O := by
            change γQ (((r ℓ).val - (r idx0).val + 1 : ℕ) : ℝ) ≠ O
            rw [← hq_γ]; exact hq_out_ne_O ℓ
          exact lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦
            hγQ_not_z0 hu_lo hu_hi
              (onPosRay_of_rot_arg_eq_pi hζ_norm (hpstar_ne_O idx0) hγu_ne hφ_p0 hpi)
  -- Step 6: Pick `w ℓ ∈ S` of color `≠ col(I_i)` inside `convexHull ℝ (insert (q_out ℓ) P)`.
  obtain ⟨p₀, hp₀I⟩ := hIi_isl.nonempty
  let ci : α := col p₀
  have hIi_col : ∀ x ∈ I_i, col x = ci := fun x hx ↦ hIi_isl.isMonochromatic.eq_of_mem hx hp₀I
  have hex_w : ∀ ℓ : Fin c, ∃ w ∈ S, col w ≠ ci ∧ w ∈ convexHull ℝ (insert (q_out ℓ) P) := by
    intro ℓ
    by_cases hdiff : col (q_out ℓ) ≠ ci
    · exact ⟨q_out ℓ, hIj_isl.subset (hq_in (finNext (r ℓ))), hdiff,
        subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
    · push Not at hdiff
      let F : Finset Point :=
        S.filter fun x ↦ x ∈ convexHull ℝ (insert (q_out ℓ) (I_i : Set Point))
      have hF_sub : I_i ⊆ F := fun x hx ↦ Finset.mem_filter.mpr
        ⟨hIi_isl.subset hx,
          subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hx))⟩
      have hq_in_F : q_out ℓ ∈ F := Finset.mem_filter.mpr
        ⟨hIj_isl.subset (hq_in (finNext (r ℓ))), subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
      have hF_hull : convexHull ℝ (F : Set Point) =
          convexHull ℝ (insert (q_out ℓ) (I_i : Set Point)) := by
        apply le_antisymm
        · exact convexHull_min (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
            (convex_convexHull ℝ _)
        · refine convexHull_mono (fun x hx ↦ ?_)
          rcases Set.mem_insert_iff.mp hx with rfl | hxI
          · exact Finset.mem_coe.mpr hq_in_F
          · exact Finset.mem_coe.mpr (hF_sub (Finset.mem_coe.mp hxI))
      have hF_isl : EuclideanGeometry.IsIslandIn S F := by
        rw [EuclideanGeometry.isIslandIn_iff_subset]
        refine ⟨Finset.filter_subset _ _, fun x hxS hxH ↦ ?_⟩
        rw [hF_hull] at hxH; exact Finset.mem_filter.mpr ⟨hxS, hxH⟩
      by_contra hall_same; push Not at hall_same
      have hF_mono : IsMonochromatic col F := by
        rw [isMonochromatic_iff]
        have hcol_eq : ∀ x ∈ F, col x = ci := fun x hx ↦ by
          by_contra hne
          exact hall_same x (Finset.mem_filter.mp hx).1 hne
            (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ _))
              (Finset.mem_filter.mp hx).2)
        intro x hx y hy
        rw [hcol_eq x hx, hcol_eq y hy]
      have hF_misl : IsMonochromaticIsland S col F :=
        isMonochromaticIsland_iff.mpr ⟨hF_isl, ⟨q_out ℓ, hq_in_F⟩, hF_mono⟩
      have hq_not_cov_i : q_out ℓ ∉ coveredBefore L i := fun hc_i ↦ by
        rcases mem_coveredBefore_iff.mp hc_i with ⟨k, hki, hqk⟩
        exact hq_not_cov (finNext (r ℓ)) (mem_coveredBefore_iff.mpr ⟨k, by omega, hqk⟩)
      have hssub : I_i \ coveredBefore L i ⊂ F \ coveredBefore L i := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset_sdiff hF_sub Finset.Subset.rfl, fun heq ↦ ?_⟩
        have hmem : q_out ℓ ∈ I_i \ coveredBefore L i := by
          rw [heq]; exact Finset.mem_sdiff.mpr ⟨hq_in_F, hq_not_cov_i⟩
        exact hq_not_P (finNext (r ℓ)) (subset_convexHull ℝ _ (Finset.mem_sdiff.mp hmem).1)
      have hmax := (((isOverlapGreedyRun_iff.mp hL).2.2 i hi).2 F hF_misl).1
      have hF_inter : F ∩ (S \ coveredBefore L i) = F \ coveredBefore L i := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hF_misl.subset h.1, h.2⟩⟩
      have hI_inter : I_i ∩ (S \ coveredBefore L i) = I_i \ coveredBefore L i := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hIi_isl.subset h.1, h.2⟩⟩
      rw [hF_inter, hI_inter] at hmax
      have hlt := Finset.card_lt_card hssub
      omega
  choose w hwS hw_col hw_hull using hex_w
  have hw_not_P : ∀ ℓ : Fin c, w ℓ ∉ P := fun ℓ hmem ↦
    hw_col ℓ (hIi_col (w ℓ) (hIi_isl.mem_of_mem_convexHull (hwS ℓ) hmem))
  have hw_ne_O : ∀ ℓ : Fin c, w ℓ ≠ O := fun ℓ h ↦ hw_not_P ℓ (h ▸ hO_P)
  have hw_decomp : ∀ ℓ : Fin c, ∃ p' ∈ P, ∃ u v : ℝ,
      0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u • q_out ℓ + v • p' = w ℓ := fun ℓ ↦ by
    have hw_h := hw_hull ℓ
    rw [TauCeti.mem_convexHull_insert] at hw_h
    rcases hw_h with hqeq | ⟨p', hp'P, u, v, hu, hv, huv, hw_eq⟩
    · exact ⟨O, hO_P, 1, 0, zero_le_one, le_rfl, by ring, by simpa using hqeq.symm⟩
    · rw [convexHull_eq_self.mpr (convex_convexHull ℝ _)] at hp'P
      exact ⟨p', hp'P, u, v, hu, hv, huv, hw_eq⟩
  have hf_w_gt : ∀ (m ℓ : Fin c), f m (pstar m) < f m (w ℓ) := by
    intro m ℓ
    obtain ⟨p', hp'P, u, v, hu, hv, huv, hw_eq⟩ := hw_decomp ℓ
    have hu_pos : 0 < u := lt_of_le_of_ne hu fun h0 ↦ by
      have hv1 : v = 1 := by linarith
      exact hw_not_P ℓ (by rw [← hw_eq, ← h0, hv1]; simpa using hp'P)
    rw [← hw_eq, hf_aff m u v (q_out ℓ) p' huv]
    have h1 : 0 ≤ f m (q_out ℓ) := hf_Q_nonneg m (subset_convexHull ℝ _ (hq_in (finNext (r ℓ))))
    have h2 : f m (pstar m) ≤ f m p' := hf_P_ge m hp'P
    have h3 := hpstar_neg m
    nlinarith
  -- Step 7: Show `w ℓ ∈ InOpenSector O (pstar ℓ) (pstar (finNext ℓ))` and apply
  -- `convex_sectorBarrier`.
  have hnot_same_ray : ∀ ℓ : Fin c, ¬ OnPosRay O (pstar ℓ) (pstar (finNext ℓ)) := by
    intro ℓ hray
    rcases (onPosRay_iff _ _ _).mp hray with ⟨lam, hlam, hEq⟩
    have hφ_eq : φ (pstar (finNext ℓ)) = φ (pstar ℓ) :=
      hφ_ray hlam (by rw [hEq, add_sub_cancel_left])
    by_cases h0 : ℓ.val = 0
    · have hℓ0 : ℓ = idx0 := Fin.ext h0
      have hnext0 : finNext ℓ = idx1 := by
        ext; simp [finNext_eq, idx1, h0, Nat.mod_eq_of_lt hc2]
      rw [hnext0, hℓ0, hφ_p0] at hφ_eq
      linarith [hφ_pstar_lt_pi idx1 Nat.one_pos]
    · by_cases hlast : ℓ.val + 1 < c
      · have hnext : finNext ℓ = ⟨ℓ.val + 1, hlast⟩ := by
          ext; simp [finNext_eq, Nat.mod_eq_of_lt hlast]
        rw [hnext] at hφ_eq
        linarith [hφ_pstar_mono (Nat.pos_of_ne_zero h0) (show ℓ < ⟨ℓ.val + 1, hlast⟩ from
          Fin.lt_def.mpr (by simp))]
      · have hnext : finNext ℓ = idx0 := by
          ext; simp [finNext_eq, idx0, show ℓ.val + 1 = c by have := ℓ.isLt; omega]
        rw [hnext, hφ_p0] at hφ_eq
        linarith [hφ_pstar_lt_pi ℓ (Nat.pos_of_ne_zero h0)]
  have hw_in_sec : ∀ ℓ : Fin c, InOpenSector O (pstar ℓ) (pstar (finNext ℓ)) (w ℓ) := by
    intro ℓ
    by_contra hnot
    obtain ⟨p', hp'P, u, v, hu, hv, huv, hw_eq⟩ := hw_decomp ℓ
    obtain ⟨z, hz_seg, hres⟩ := segment_crosses_sector_boundary
      (hpstar_ne_O ℓ) (hpstar_ne_O (finNext ℓ)) (hnot_same_ray ℓ) hnot (hq_out_sector ℓ)
    rcases hz_seg with ⟨α, β, hα, hβ, hαβ, hz_eq⟩
    have hfz_ge : ∀ m : Fin c, f m (pstar m) ≤ f m z := fun m ↦ by
      have h1 : f m (pstar m) ≤ f m (w ℓ) := (hf_w_gt m ℓ).le
      have h2 : f m (pstar m) ≤ f m (q_out ℓ) :=
        le_trans (hpstar_neg m).le (hf_Q_nonneg m (subset_convexHull ℝ _ (hq_in (finNext (r ℓ)))))
      rw [← hz_eq, hf_aff m α β (w ℓ) (q_out ℓ) hαβ]
      have hsum : α * f m (pstar m) + β * f m (pstar m) = f m (pstar m) := by
        linear_combination f m (pstar m) * hαβ
      linarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]
    have hz_P : z ∈ P := by
      rcases hres with rfl | hray1 | hray2
      · exact hO_P
      · rcases (onPosRay_iff _ _ _).mp hray1 with ⟨lam, hlam, hz_ray⟩
        have hcomb : z = (1 - lam) • O + lam • pstar ℓ := by
          rw [hz_ray]; ext k; fin_cases k <;> (simp; ring)
        have hle1 : lam ≤ 1 := by
          have h1 : f ℓ z = (1 - lam) * f ℓ O + lam * f ℓ (pstar ℓ) := by
            rw [hcomb, hf_aff ℓ _ _ _ _ (by ring)]
          nlinarith [hf_O_pos ℓ, hpstar_neg ℓ, hfz_ge ℓ]
        rw [hcomb]
        exact (convex_convexHull ℝ _) hO_P (subset_convexHull ℝ _ (hpstar_in ℓ))
          (by linarith) hlam.le (by ring)
      · rcases (onPosRay_iff _ _ _).mp hray2 with ⟨lam, hlam, hz_ray⟩
        have hcomb : z = (1 - lam) • O + lam • pstar (finNext ℓ) := by
          rw [hz_ray]; ext k; fin_cases k <;> (simp; ring)
        have hle1 : lam ≤ 1 := by
          have h1 : f (finNext ℓ) z = (1 - lam) * f (finNext ℓ) O +
              lam * f (finNext ℓ) (pstar (finNext ℓ)) := by
            rw [hcomb, hf_aff (finNext ℓ) _ _ _ _ (by ring)]
          nlinarith [hf_O_pos (finNext ℓ), hpstar_neg (finNext ℓ), hfz_ge (finNext ℓ)]
        rw [hcomb]
        exact (convex_convexHull ℝ _) hO_P (subset_convexHull ℝ _ (hpstar_in (finNext ℓ)))
          (by linarith) hlam.le (by ring)
    have hu_pos : 0 < u := lt_of_le_of_ne hu fun h0 ↦ by
      have hv1 : v = 1 := by linarith
      exact hw_not_P ℓ (by rw [← hw_eq, ← h0, hv1]; simpa using hp'P)
    have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
      have hβ1 : β = 1 := by linarith
      have hz_q : z = q_out ℓ := by rw [← hz_eq, ← h0, hβ1]; simp
      exact hq_not_P (finNext (r ℓ)) (show q_out ℓ ∈ P by rw [← hz_q]; exact hz_P)
    have hden_pos : 0 < α * u + β := by nlinarith
    have hw_pz : w ℓ = (β * v / (α * u + β)) • p' + (u / (α * u + β)) • z := by
      have hz_exp : z = (α * u + β) • q_out ℓ + (α * v) • p' := by
        rw [← hz_eq, ← hw_eq, smul_add, smul_smul, smul_smul, add_assoc,
          add_comm ((α * v) • p'), ← add_assoc, ← add_smul]
      have hc1 : β * v / (α * u + β) + u / (α * u + β) * (α * v) = v := by
        field_simp [hden_pos.ne']; ring
      have hc2 : u / (α * u + β) * (α * u + β) = u := by
        field_simp [hden_pos.ne']
      rw [hz_exp, smul_add, smul_smul, smul_smul, hc2, ← add_assoc,
        add_comm ((β * v / (α * u + β)) • p'), add_assoc, ← add_smul, hc1, hw_eq]
    have hw_P : w ℓ ∈ P := by
      rw [hw_pz]
      exact (convex_convexHull ℝ _) hp'P hz_P (div_nonneg (mul_nonneg hβ hv) hden_pos.le)
        (div_nonneg hu hden_pos.le) (by
          rw [← add_div, div_eq_one_iff_eq hden_pos.ne']
          linear_combination β * huv - u * hαβ)
    exact hw_not_P ℓ hw_P
  have hS_sec_conv : ∀ ℓ : Fin c,
      Convex ℝ {z : Point |
        f ℓ (pstar ℓ) ≤ f ℓ z ∧ f (finNext ℓ) (pstar (finNext ℓ)) ≤ f (finNext ℓ) z ∧
        (InOpenSector O (pstar ℓ) (pstar (finNext ℓ)) z → z ∈ P)} := fun ℓ ↦
    convex_sectorBarrier (convex_convexHull ℝ _) hO_P
      (subset_convexHull ℝ _ (hpstar_in ℓ)) (subset_convexHull ℝ _ (hpstar_in (finNext ℓ)))
      (hpstar_ne_O ℓ) (hpstar_ne_O (finNext ℓ)) (hnot_same_ray ℓ)
      (hf_aff ℓ) (hf_aff (finNext ℓ))
      (hf_O_pos ℓ) (hpstar_neg ℓ) (hf_O_pos (finNext ℓ)) (hpstar_neg (finNext ℓ))
  -- Step 8: Assemble the `2 * c` alternating points and apply Lemma `lemma:kgon`.
  have hφ_w_bounds : ∀ ℓ : Fin c,
      (if ℓ.val = 0 then True else φ (pstar ℓ) < φ (w ℓ)) ∧
      φ (w ℓ) < (if h : ℓ.val + 1 < c then φ (pstar ⟨ℓ.val + 1, h⟩) else Real.pi) := by
    intro ℓ
    have hrot_sec : InOpenSector 0 (rotPt ζ (pstar ℓ - O)) (rotPt ζ (pstar (finNext ℓ) - O))
        (rotPt ζ (w ℓ - O)) := (inOpenSector_rotPt_iff hζ_norm _ _ _ _).mp (hw_in_sec ℓ)
    by_cases h0 : ℓ.val = 0
    · have hℓ0 : ℓ = idx0 := Fin.ext h0
      have hnext0 : finNext ℓ = idx1 := by
        ext; simp [finNext_eq, idx1, h0, Nat.mod_eq_of_lt hc2]
      rw [hnext0, hℓ0] at hrot_sec
      have hlt := (inOpenSector_iff_arg_lt_of_pi (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
        (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _)) (rotPt_sub_ne_zero hζ_norm (hw_ne_O _))
        (by simpa [φ] using hφ_p0)
        (by simpa [φ] using hφ_pstar_lt_pi idx1 Nat.one_pos)).mp hrot_sec
      have h01 : 0 + 1 < c := by omega
      simp only [h0, ↓reduceIte, true_and, h01, ↓reduceDIte]
      simpa only [hℓ0, φ, sub_zero] using hlt
    · have hℓp : 0 < ℓ.val := Nat.pos_of_ne_zero h0
      simp only [h0, ↓reduceIte]
      by_cases hlast : ℓ.val + 1 < c
      · have hnext : finNext ℓ = ⟨ℓ.val + 1, hlast⟩ := by
          ext; simp [finNext_eq, Nat.mod_eq_of_lt hlast]
        rw [hnext] at hrot_sec
        have harg_lt : φ (pstar ℓ) < φ (pstar ⟨ℓ.val + 1, hlast⟩) :=
          hφ_pstar_mono hℓp (Fin.lt_def.mpr (by simp))
        have hbet := (inOpenSector_iff_arg_between (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
          (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _)) (rotPt_sub_ne_zero hζ_norm (hw_ne_O _))
          (by simpa [φ] using harg_lt)).mp hrot_sec
        simp only [hlast, ↓reduceDIte]; simpa only [φ, sub_zero] using hbet
      · have hnext : finNext ℓ = idx0 := by
          ext; simp [finNext_eq, idx0, show ℓ.val + 1 = c by have := ℓ.isLt; omega]
        rw [hnext] at hrot_sec
        have harg_lt : φ (pstar ℓ) < φ (pstar idx0) := by
          rw [hφ_p0]; exact hφ_pstar_lt_pi ℓ hℓp
        have hbet := (inOpenSector_iff_arg_between (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
          (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _)) (rotPt_sub_ne_zero hζ_norm (hw_ne_O _))
          (by simpa [φ] using harg_lt)).mp hrot_sec
        simp only [hlast, ↓reduceDIte]; rw [← hφ_p0]; simpa only [φ, sub_zero] using hbet
  let pts : Fin (2 * c) → Point := fun k ↦
    if k.val % 2 = 0 then w ⟨k.val / 2, by have := k.isLt; omega⟩
    else pstar ⟨(k.val / 2 + 1) % c, Nat.mod_lt _ hc0⟩
  have hpts_S : ∀ k : Fin (2 * c), pts k ∈ S := fun k ↦ by
    simp only [pts]; split_ifs
    · exact hwS _
    · exact hIi_isl.subset (hpstar_in _)
  have hpts_alt : IsAlternatingCyclicColors col pts := by
    rw [isAlternatingCyclicColors_iff]
    intro k; simp only [pts, finNext_eq]; have hklt := k.isLt
    by_cases heven : k.val % 2 = 0
    · have hnext_odd : ((k.val + 1) % (2 * c)) % 2 = 1 := by
        rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 2 * c)]; omega
      simp only [heven, ↓reduceIte, hnext_odd, Nat.one_ne_zero]
      rw [hIi_col _ (hpstar_in _)]; exact hw_col _
    · have hnext_even : ((k.val + 1) % (2 * c)) % 2 = 0 := by
        by_cases hl : k.val + 1 < 2 * c
        · rw [Nat.mod_eq_of_lt hl]; omega
        · rw [show k.val + 1 = 2 * c by omega, Nat.mod_self]
      simp only [heven, ↓reduceIte, hnext_even]
      rw [hIi_col _ (hpstar_in _)]; exact (hw_col _).symm
  have hφ_pts_mono : StrictMono (fun k : Fin (2 * c) ↦ φ (pts k)) := by
    have hstep : ∀ (k : ℕ) (hk : k + 1 < 2 * c),
        φ (pts ⟨k, by omega⟩) < φ (pts ⟨k + 1, hk⟩) := by
      intro k hk
      by_cases heven : k % 2 = 0
      · have hk1_odd : (k + 1) % 2 ≠ 0 := by omega
        simp only [pts, heven, ↓reduceIte, hk1_odd]
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        rw [hdiv]
        have hwb := (hφ_w_bounds ⟨k / 2, by omega⟩).2
        by_cases hlast : k / 2 + 1 < c
        · simp only [hlast, ↓reduceDIte] at hwb
          simpa only [Nat.mod_eq_of_lt hlast] using hwb
        · have heq : k / 2 + 1 = c := by omega
          simp only [hlast, ↓reduceDIte] at hwb
          have hfin : (⟨(k / 2 + 1) % c, Nat.mod_lt _ hc0⟩ : Fin c) = idx0 :=
            Fin.ext (by dsimp only [idx0]; rw [heq, Nat.mod_self])
          rw [hfin, hφ_p0]; exact hwb
      · have hk1_even : (k + 1) % 2 = 0 := by omega
        simp only [pts, heven, ↓reduceIte, hk1_even]
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hlt_c : k / 2 + 1 < c := by omega
        have hwb := (hφ_w_bounds ⟨(k + 1) / 2, by omega⟩).1
        simp only [show (k + 1) / 2 ≠ 0 by omega, ↓reduceIte] at hwb
        have hfin : (⟨(k / 2 + 1) % c, Nat.mod_lt _ hc0⟩ : Fin c) =
            ⟨(k + 1) / 2, by omega⟩ := Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hlt_c, hdiv])
        rw [hfin]; exact hwb
    intro k₁ k₂ h12
    have hrec : ∀ d : ℕ, ∀ (a' b' : Fin (2 * c)), a'.val < b'.val → b'.val - a'.val = d →
        φ (pts a') < φ (pts b') := by
      intro d
      induction d with
      | zero => intro a' b' hlt h0; omega
      | succ d ihd =>
        intro a' b' hlt hdiff
        have hb'_lt : b'.val < 2 * c := b'.isLt
        rcases eq_or_ne d 0 with rfl | hd0
        · have hb_eq : b' = ⟨a'.val + 1, by omega⟩ := Fin.ext (by change b'.val = a'.val + 1; omega)
          rw [hb_eq]; exact hstep a'.val (by omega)
        · have hlt1 : a'.val + 1 < 2 * c := by omega
          exact lt_trans (hstep a'.val hlt1)
            (ihd ⟨a'.val + 1, hlt1⟩ b' (by change a'.val + 1 < b'.val; omega)
              (by change b'.val - (a'.val + 1) = d; omega))
    exact hrec (k₂.val - k₁.val) k₁ k₂ (Fin.lt_def.mp h12) rfl
  let pts' : Fin (2 * c) → Point := fun k ↦ rotPt ζ (pts k - O)
  have hpts'_cyc : IsCyclicConvexOrder pts' := by
    refine isCyclicConvexOrder_of_arg_strictMono (O := 0) (fun k h0 ↦ ?_)
      (by simpa only [sub_zero] using hφ_pts_mono) (fun k hk_in ↦ ?_)
    · have hptsO : pts k = O := by
        by_contra hne; exact rotPt_sub_ne_zero hζ_norm hne h0
      simp only [pts] at hptsO; split_ifs at hptsO
      · exact hw_ne_O _ hptsO
      · exact hpstar_ne_O _ hptsO
    · have hmem_orig : pts k ∈
          convexHull ℝ (insert O ((Finset.univ.erase k).image pts : Set Point)) := by
        have hsub : insert (0 : Point) ((Finset.univ.erase k).image pts' : Set Point) =
            rotPt ζ '' ((fun x ↦ x - O) ''
              insert O ((Finset.univ.erase k).image pts : Set Point)) := by
          ext y
          simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, Set.mem_image, pts']
          constructor
          · rintro (rfl | ⟨j, hjk, rfl⟩)
            · exact ⟨0, ⟨O, Or.inl rfl, sub_self O⟩, rotPt_zero ζ⟩
            · exact ⟨pts j - O, ⟨pts j, Or.inr ⟨j, hjk, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, rfl | ⟨j, hjk, rfl⟩, rfl⟩, rfl⟩
            · left; rw [sub_self, rotPt_zero]
            · right; exact ⟨j, hjk, rfl⟩
        rw [hsub, mem_convexHull_rotPt hζ_norm] at hk_in
        have htr : pts k - O ∈ (fun x ↦ x - O) ''
            convexHull ℝ (insert O ((Finset.univ.erase k).image pts : Set Point)) := by
          have hconv_img : Convex ℝ ((fun x : Point ↦ x - O) ''
              convexHull ℝ (insert O ((Finset.univ.erase k).image pts : Set Point))) := by
            rintro _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩ u v hu hv huv
            refine ⟨u • a' + v • b', (convex_convexHull ℝ _) ha' hb' hu hv huv, ?_⟩
            ext m; fin_cases m
            · change (u • a' + v • b') 0 - O 0 = u * (a' 0 - O 0) + v * (b' 0 - O 0)
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              linear_combination (O 0) * huv
            · change (u • a' + v • b') 1 - O 1 = u * (a' 1 - O 1) + v * (b' 1 - O 1)
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              linear_combination (O 1) * huv
          exact convexHull_min (Set.image_mono (subset_convexHull ℝ _)) hconv_img hk_in
        rcases htr with ⟨y, hy, hyEq⟩
        have : y = pts k := by have := congr_arg (· + O) hyEq; simpa using this
        exact this ▸ hy
      by_cases heven : k.val % 2 = 0
      · let ℓ : Fin c := ⟨k.val / 2, by have := k.isLt; omega⟩
        have hptsk : pts k = w ℓ := by simp [pts, heven, ℓ]
        rw [hptsk] at hmem_orig
        have hsub_S : insert O ((Finset.univ.erase k).image pts : Set Point) ⊆
            {z : Point |
              f ℓ (pstar ℓ) ≤ f ℓ z ∧ f (finNext ℓ) (pstar (finNext ℓ)) ≤ f (finNext ℓ) z ∧
              (InOpenSector O (pstar ℓ) (pstar (finNext ℓ)) z → z ∈ P)} := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hximg
          · exact ⟨(lt_trans (hpstar_neg ℓ) (hf_O_pos ℓ)).le,
              (lt_trans (hpstar_neg (finNext ℓ)) (hf_O_pos (finNext ℓ))).le, fun _ ↦ hO_P⟩
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hximg) with ⟨j, hj_e, rfl⟩
            have hjk : j ≠ k := (Finset.mem_erase.mp hj_e).1
            by_cases hjeven : j.val % 2 = 0
            · let m : Fin c := ⟨j.val / 2, by have := j.isLt; omega⟩
              have hptsj : pts j = w m := by simp [pts, hjeven, m]
              have hmℓ : m ≠ ℓ := fun h ↦ hjk (Fin.ext (by
                have hv := congr_arg Fin.val h; dsimp only [m, ℓ] at hv; omega))
              rw [hptsj]
              refine ⟨(hf_w_gt ℓ m).le, (hf_w_gt (finNext ℓ) m).le, fun hsec ↦ ?_⟩
              exfalso
              have hrot_s : InOpenSector 0 (rotPt ζ (pstar ℓ - O))
                  (rotPt ζ (pstar (finNext ℓ) - O)) (rotPt ζ (w m - O)) :=
                (inOpenSector_rotPt_iff hζ_norm _ _ _ _).mp hsec
              have hm_b := hφ_w_bounds m
              by_cases hℓ0 : ℓ.val = 0
              · have hℓeq : ℓ = idx0 := Fin.ext hℓ0
                have hnext0 : finNext ℓ = idx1 := by
                  ext; simp [finNext_eq, idx1, hℓ0, Nat.mod_eq_of_lt hc2]
                rw [hnext0, hℓeq] at hrot_s
                have hlt := (inOpenSector_iff_arg_lt_of_pi
                  (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
                  (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
                  (rotPt_sub_ne_zero hζ_norm (hw_ne_O _))
                  (by simpa [φ] using hφ_p0)
                  (by simpa [φ] using hφ_pstar_lt_pi idx1 Nat.one_pos)).mp hrot_s
                have hm_pos : 0 < m.val :=
                  Nat.pos_of_ne_zero fun h0 ↦ hmℓ (Fin.ext (h0.trans hℓ0.symm))
                have h1 : φ (pstar m) < φ (w m) := by simpa [hm_pos.ne'] using hm_b.1
                have hle : φ (pstar idx1) ≤ φ (pstar m) := by
                  rcases eq_or_lt_of_le (show 1 ≤ m.val by omega) with h | h
                  · rw [show m = idx1 from Fin.ext h.symm]
                  · exact (hφ_pstar_mono Nat.one_pos (Fin.lt_def.mpr h)).le
                simp only [sub_zero] at hlt
                change φ (w m) < φ (pstar idx1) at hlt
                linarith
              · have hℓp : 0 < ℓ.val := Nat.pos_of_ne_zero hℓ0
                by_cases hlast : ℓ.val + 1 < c
                · have hnext : finNext ℓ = ⟨ℓ.val + 1, hlast⟩ := by
                    ext; simp [finNext_eq, Nat.mod_eq_of_lt hlast]
                  rw [hnext] at hrot_s
                  have harg_lt : φ (pstar ℓ) < φ (pstar ⟨ℓ.val + 1, hlast⟩) :=
                    hφ_pstar_mono hℓp (Fin.lt_def.mpr (by simp))
                  have hbet := (inOpenSector_iff_arg_between
                    (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
                    (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
                    (rotPt_sub_ne_zero hζ_norm (hw_ne_O _))
                    (by simpa [φ] using harg_lt)).mp hrot_s
                  simp only [sub_zero] at hbet
                  change φ (pstar ℓ) < φ (w m) ∧ φ (w m) < φ (pstar ⟨ℓ.val + 1, hlast⟩) at hbet
                  rcases lt_or_gt_of_ne hmℓ with hlt | hgt
                  · have hm_lt : m.val + 1 < c := by have := Fin.lt_def.mp hlt; omega
                    have h2 : φ (w m) < φ (pstar ⟨m.val + 1, hm_lt⟩) := by
                      simpa [hm_lt] using hm_b.2
                    have hle : φ (pstar ⟨m.val + 1, hm_lt⟩) ≤ φ (pstar ℓ) := by
                      rcases eq_or_lt_of_le (show m.val + 1 ≤ ℓ.val by
                        have := Fin.lt_def.mp hlt; omega) with h | h
                      · rw [show (⟨m.val + 1, hm_lt⟩ : Fin c) = ℓ from Fin.ext h]
                      · exact (hφ_pstar_mono (by simp) (Fin.lt_def.mpr h)).le
                    linarith
                  · have hm_pos : 0 < m.val := by have := Fin.lt_def.mp hgt; omega
                    have h1 : φ (pstar m) < φ (w m) := by simpa [hm_pos.ne'] using hm_b.1
                    have hle : φ (pstar ⟨ℓ.val + 1, hlast⟩) ≤ φ (pstar m) := by
                      rcases eq_or_lt_of_le (show ℓ.val + 1 ≤ m.val by
                        have := Fin.lt_def.mp hgt; omega) with h | h
                      · rw [show (⟨ℓ.val + 1, hlast⟩ : Fin c) = m from Fin.ext h]
                      · exact (hφ_pstar_mono (by simp) (Fin.lt_def.mpr h)).le
                    linarith
                · have hnext : finNext ℓ = idx0 := by
                    ext; simp [finNext_eq, idx0, show ℓ.val + 1 = c by have := ℓ.isLt; omega]
                  rw [hnext] at hrot_s
                  have harg_lt : φ (pstar ℓ) < φ (pstar idx0) := by
                    rw [hφ_p0]; exact hφ_pstar_lt_pi ℓ hℓp
                  have hbet := (inOpenSector_iff_arg_between
                    (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
                    (rotPt_sub_ne_zero hζ_norm (hpstar_ne_O _))
                    (rotPt_sub_ne_zero hζ_norm (hw_ne_O _))
                    (by simpa [φ] using harg_lt)).mp hrot_s
                  simp only [sub_zero] at hbet
                  change φ (pstar ℓ) < φ (w m) ∧ φ (w m) < φ (pstar idx0) at hbet
                  have hm_lt : m < ℓ := lt_of_le_of_ne (Fin.le_def.mpr (by
                    have := m.isLt; omega)) hmℓ
                  have hm1 : m.val + 1 < c := by have := Fin.lt_def.mp hm_lt; omega
                  have h2 : φ (w m) < φ (pstar ⟨m.val + 1, hm1⟩) := by simpa [hm1] using hm_b.2
                  have hle : φ (pstar ⟨m.val + 1, hm1⟩) ≤ φ (pstar ℓ) := by
                    rcases eq_or_lt_of_le (show m.val + 1 ≤ ℓ.val by
                      have := Fin.lt_def.mp hm_lt; omega) with h | h
                    · rw [show (⟨m.val + 1, hm1⟩ : Fin c) = ℓ from Fin.ext h]
                    · exact (hφ_pstar_mono (by simp) (Fin.lt_def.mpr h)).le
                  linarith
            · let m : Fin c := ⟨(j.val / 2 + 1) % c, Nat.mod_lt _ hc0⟩
              have hptsj : pts j = pstar m := by simp [pts, hjeven, m]
              rw [hptsj]
              exact ⟨hf_P_ge ℓ (subset_convexHull ℝ _ (hpstar_in m)),
                hf_P_ge (finNext ℓ) (subset_convexHull ℝ _ (hpstar_in m)),
                fun _ ↦ subset_convexHull ℝ _ (hpstar_in m)⟩
        have hw_in_S := convexHull_min hsub_S (hS_sec_conv ℓ) hmem_orig
        exact hw_not_P ℓ (hw_in_S.2.2 (hw_in_sec ℓ))
      · let m : Fin c := ⟨(k.val / 2 + 1) % c, Nat.mod_lt _ hc0⟩
        have hptsk : pts k = pstar m := by simp [pts, heven, m]
        rw [hptsk] at hmem_orig
        have hstrict : ∀ x ∈ insert O ((Finset.univ.erase k).image pts : Set Point),
            f m (pstar m) < f m x := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hximg
          · exact lt_trans (hpstar_neg m) (hf_O_pos m)
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hximg) with ⟨j, hj_e, rfl⟩
            have hjk : j ≠ k := (Finset.mem_erase.mp hj_e).1
            by_cases hjeven : j.val % 2 = 0
            · simp only [pts, hjeven, ↓reduceIte]; exact hf_w_gt m _
            · let m' : Fin c := ⟨(j.val / 2 + 1) % c, Nat.mod_lt _ hc0⟩
              have hptsj : pts j = pstar m' := by simp [pts, hjeven, m']
              have hm'm : m' ≠ m := fun h ↦ hjk (Fin.ext (by
                have hv := congr_arg Fin.val h; dsimp only [m, m'] at hv
                have hjlt := j.isLt; have hklt := k.isLt
                by_cases hjc : j.val / 2 + 1 < c <;> by_cases hkc : k.val / 2 + 1 < c
                · rw [Nat.mod_eq_of_lt hjc, Nat.mod_eq_of_lt hkc] at hv; omega
                · rw [Nat.mod_eq_of_lt hjc, show k.val / 2 + 1 = c by omega, Nat.mod_self] at hv
                  omega
                · rw [show j.val / 2 + 1 = c by omega, Nat.mod_self, Nat.mod_eq_of_lt hkc] at hv
                  omega
                · omega))
              rw [hptsj]
              exact lt_trans (hpstar_neg m) (hpstar_pos_other hm'm)
        have hconv_gt : Convex ℝ {x : Point | f m (pstar m) < f m x} := by
          intro a' ha' b' hb' u v hu hv huv
          change f m (pstar m) < f m a' at ha'
          change f m (pstar m) < f m b' at hb'
          change f m (pstar m) < f m (u • a' + v • b')
          rw [hf_aff m u v a' b' huv]
          have hsum : u * f m (pstar m) + v * f m (pstar m) = f m (pstar m) := by
            linear_combination f m (pstar m) * huv
          rcases eq_or_lt_of_le hu with rfl | hup
          · have hv1 : v = 1 := by linarith
            rw [hv1]; linarith
          · linarith [mul_lt_mul_of_pos_left ha' hup, mul_le_mul_of_nonneg_left hb'.le hv]
        have hmem_gt : f m (pstar m) < f m (pstar m) :=
          convexHull_min (fun x hx ↦ hstrict x hx) hconv_gt hmem_orig
        exact lt_irrefl _ hmem_gt
  have hpts_cyc : IsCyclicConvexOrder pts := isCyclicConvexOrder_iff.mpr fun i₁ i₂ i₃ h12 h23 ↦ by
    have hpos := isCyclicConvexOrder_iff.mp hpts'_cyc i₁ i₂ i₃ h12 h23
    have hsub1 : pts' i₂ - pts' i₁ = rotPt ζ (pts i₂ - pts i₁) := by
      simp only [pts', ← rotPt_sub, sub_sub_sub_cancel_right]
    have hsub2 : pts' i₃ - pts' i₁ = rotPt ζ (pts i₃ - pts i₁) := by
      simp only [pts', ← rotPt_sub, sub_sub_sub_cancel_right]
    rw [hsub1, hsub2, det2_rotPt ζ hζ_norm] at hpos
    exact hpos
  have hkgon := optPartition_ge_of_alternating_convexPosition (by omega : 1 ≤ c)
    hpts_S hpts_cyc hpts_alt
  exact Nat.le_of_succ_le hkgon

/-- **Lemma `lemma:greedy-island-intersection-bound`** (`main.tex:508-510`):
For any general-position colored point set `(S, col)` and any two islands `I_i = L[i]`,
`I_j = L[j]` (`i < j`, both of cardinality `≥ 3`) chosen by an overlap-greedy run `L`,
`frontier (convexHull ℝ I_i) ∩ frontier (convexHull ℝ I_j)` is finite and has at most
`2 * optPartition S col` points. -/
theorem greedy_island_boundary_intersections_le {α : Type*}
    {S : Finset Point} {col : Point → α} (hgp : InGeneralPosition S)
    {L : List (Finset Point)} (hL : IsOverlapGreedyRun S col L)
    {i j : ℕ} (hij : i < j) (hj : j < L.length)
    (h3i : 3 ≤ L[i].card) (h3j : 3 ≤ L[j].card) :
    (frontier (convexHull ℝ (L[i] : Set Point)) ∩
        frontier (convexHull ℝ (L[j] : Set Point))).Finite ∧
      (frontier (convexHull ℝ (L[i] : Set Point)) ∩
        frontier (convexHull ℝ (L[j] : Set Point))).ncard ≤ 2 * optPartition S col := by
  classical
  have hi : i < L.length := lt_trans hij hj
  set I_i := L[i]
  set I_j := L[j]
  set P : Set Point := convexHull ℝ (I_i : Set Point)
  set Q : Set Point := convexHull ℝ (I_j : Set Point)
  have hIi_isl : IsMonochromaticIsland S col I_i :=
    (isOverlapGreedyRun_iff.mp hL).1 I_i (List.getElem_mem hi)
  have hIj_isl : IsMonochromaticIsland S col I_j :=
    (isOverlapGreedyRun_iff.mp hL).1 I_j (List.getElem_mem hj)
  have hgp_i : InGeneralPosition I_i :=
    inGeneralPosition_iff.mpr fun a ha b hb c hc ↦
      inGeneralPosition_iff.mp hgp a (hIi_isl.subset ha) b (hIi_isl.subset hb) c (hIi_isl.subset hc)
  have hgp_j : InGeneralPosition I_j :=
    inGeneralPosition_iff.mpr fun a ha b hb c hc ↦
      inGeneralPosition_iff.mp hgp a (hIj_isl.subset ha) b (hIj_isl.subset hb) c (hIj_isl.subset hc)
  obtain ⟨a, ha3, p, hp_cyc, hp_in, _, hP_eq⟩ :=
    exists_cyclicConvexOrder_of_generalPosition h3i hgp_i
  change P = convexHull ℝ (Set.range p) at hP_eq
  obtain ⟨b, hb3, q, hq_cyc, hq_in, hq_ext, hQ_eq⟩ :=
    exists_cyclicConvexOrder_of_generalPosition h3j hgp_j
  change Q = convexHull ℝ (Set.range q) at hQ_eq
  have hq_not_cov : ∀ s : Fin b, q s ∉ coveredBefore L j := fun s ↦
    hL.extreme_notMem_coveredBefore hj (hq_in s) (hq_ext s)
  have hq_not_P : ∀ s : Fin b, q s ∉ P := fun s hmem ↦ by
    have hmem_Ii : q s ∈ I_i := hIi_isl.mem_of_mem_convexHull (hIj_isl.subset (hq_in s)) hmem
    exact hq_not_cov s (mem_coveredBefore_iff.mpr ⟨i, by omega, hmem_Ii⟩)
  have hno_vtx : ∀ (s : Fin b) (r : Fin a), p r ∉ segment ℝ (q s) (q (finNext s)) := by
    intro s r hmem
    have hne1 : p r ≠ q s := fun h ↦ hq_not_P s (h ▸ subset_convexHull ℝ _ (hp_in r))
    have hne2 : p r ≠ q (finNext s) :=
      fun h ↦ hq_not_P (finNext s) (h ▸ subset_convexHull ℝ _ (hp_in r))
    have hne3 : q s ≠ q (finNext s) := fun h ↦ by
      have h1 := hq_cyc.injective hb3 h
      have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
      by_cases hl : s.val + 1 < b
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : s.val + 1 = b := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hcol : Collinear ℝ ({p r, q s, q (finNext s)} : Set Point) := by
      rcases hmem with ⟨u, v, _, _, huv, hEq⟩
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨q s, q (finNext s) - q s, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨v, ?_⟩
        rw [← hEq, vadd_eq_add]
        ext c; fin_cases c
        · change u * q s 0 + v * q (finNext s) 0 = v * (q (finNext s) 0 - q s 0) + q s 0
          linear_combination (q s 0) * huv
        · change u * q s 1 + v * q (finNext s) 1 = v * (q (finNext s) 1 - q s 1) + q s 1
          linear_combination (q s 1) * huv
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    exact inGeneralPosition_iff.mp hgp (p r) (hIi_isl.subset (hp_in r))
      (q s) (hIj_isl.subset (hq_in s)) (q (finNext s)) (hIj_isl.subset (hq_in (finNext s)))
      hne1 hne2 hne3 hcol
  have hno_col : ∀ (s : Fin b) (r : Fin a),
      ¬ (det2 (p (finNext r) - p r) (q s - p r) = 0 ∧
        det2 (p (finNext r) - p r) (q (finNext s) - p r) = 0) := by
    intro s r ⟨h0, _⟩
    have hne1 : p r ≠ p (finNext r) := fun h ↦ by
      have h1 := hp_cyc.injective ha3 h
      have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
      by_cases hl : r.val + 1 < a
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : r.val + 1 = a := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hne2 : q s ≠ p r := fun h ↦ hq_not_P s (h ▸ subset_convexHull ℝ _ (hp_in r))
    have hne3 : q s ≠ p (finNext r) :=
      fun h ↦ hq_not_P s (h ▸ subset_convexHull ℝ _ (hp_in (finNext r)))
    obtain ⟨t, ht⟩ := exists_smul_of_det2_eq_zero (sub_ne_zero.mpr hne1.symm) h0
    have hcol : Collinear ℝ ({q s, p r, p (finNext r)} : Set Point) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p r, p (finNext r) - p r, fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨t, by rw [vadd_eq_add, ← ht]; abel⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    exact inGeneralPosition_iff.mp hgp (q s) (hIj_isl.subset (hq_in s))
      (p r) (hIi_isl.subset (hp_in r)) (p (finNext r)) (hIi_isl.subset (hp_in (finNext r)))
      hne2 hne3 hne1 hcol
  let E_hit : Finset (Fin b) :=
    Finset.univ.filter fun s ↦ (segment ℝ (q s) (q (finNext s)) ∩ P).Nonempty
  have hedge_info : ∀ s ∈ E_hit, ∃ t_min t_max : ℝ,
      0 < t_min ∧ t_min < t_max ∧ t_max < 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) • q s + t • q (finNext s) ∈ P ↔ t ∈ Set.Icc t_min t_max)) ∧
      (∀ t ∈ Set.Ioo t_min t_max,
        (1 - t) • q s + t • q (finNext s) ∈ interior P) ∧
      (segment ℝ (q s) (q (finNext s)) ∩ frontier P =
        {(1 - t_min) • q s + t_min • q (finNext s),
         (1 - t_max) • q s + t_max • q (finNext s)}) := by
    intro s hs
    have hne := (Finset.mem_filter.mp hs).2
    rw [hP_eq] at hne ⊢
    exact edge_inter_polygon_interval ha3 hp_cyc (hP_eq ▸ hq_not_P s)
      (hP_eq ▸ hq_not_P (finNext s)) (hno_vtx s) (hno_col s) hne
  choose tmin tmax htmin_pos htmin_lt htmax_lt hmem_Icc hint_Ioo hfront_eq using
    fun s : {x // x ∈ E_hit} ↦ hedge_info s.1 s.2
  let interFinset : Finset Point :=
    E_hit.attach.biUnion fun s ↦
      {(1 - tmin s) • q s.1 + tmin s • q (finNext s.1),
       (1 - tmax s) • q s.1 + tmax s • q (finNext s.1)}
  have hfront_sub : frontier P ∩ frontier Q ⊆ (interFinset : Set Point) := by
    intro x ⟨hxP, hxQ⟩
    rw [hQ_eq, hq_cyc.frontier_convexHull_eq hb3, Set.mem_iUnion] at hxQ
    rcases hxQ with ⟨s, hxs⟩
    have hs_hit : s ∈ E_hit := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxs, ?_⟩
      have hclP : IsClosed P := by
        rw [hP_eq]; exact ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
      rw [frontier, hclP.closure_eq] at hxP; exact hxP.1
    have hx_in : x ∈ segment ℝ (q s) (q (finNext s)) ∩ frontier P := ⟨hxs, hxP⟩
    rw [hfront_eq ⟨s, hs_hit⟩] at hx_in
    simp only [interFinset, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_attach,
      Finset.coe_insert, Finset.coe_singleton, exists_prop, true_and]
    exact ⟨⟨s, hs_hit⟩, hx_in⟩
  have hfinite : (frontier P ∩ frontier Q).Finite := interFinset.finite_toSet.subset hfront_sub
  have hncard_le : (frontier P ∩ frontier Q).ncard ≤ 2 * E_hit.card := by
    calc (frontier P ∩ frontier Q).ncard
        ≤ (interFinset : Set Point).ncard := Set.ncard_le_ncard hfront_sub interFinset.finite_toSet
      _ = interFinset.card := Set.ncard_coe_finset interFinset
      _ ≤ ∑ _s ∈ E_hit.attach, 2 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two)
      _ = 2 * E_hit.card := by simp [mul_comm]
  refine ⟨hfinite, ?_⟩
  let c := E_hit.card
  by_cases hc2 : c < 2
  · have hopt_pos : 1 ≤ optPartition S col :=
      optPartition_pos_of_nonempty (hIi_isl.nonempty.mono hIi_isl.subset)
    omega
  · push Not at hc2
    let r : Fin c ↪o Fin b := E_hit.orderEmbOfFin rfl
    have hr_mem : ∀ ℓ : Fin c, r ℓ ∈ E_hit := fun ℓ ↦ Finset.orderEmbOfFin_mem E_hit rfl ℓ
    let r_sub (ℓ : Fin c) : {x // x ∈ E_hit} := ⟨r ℓ, hr_mem ℓ⟩
    -- Step 1: Pick `O ∈ interior P ∩ interior Q`.
    have hex_O : ∃ O : Point, O ∈ interior P ∧ O ∈ interior Q := by
      let s0 := r_sub ⟨0, by omega⟩
      let t_mid := (tmin s0 + tmax s0) / 2
      let m := (1 - t_mid) • q s0.1 + t_mid • q (finNext s0.1)
      have hm_intP : m ∈ interior P :=
        hint_Ioo s0 t_mid ⟨by dsimp only [t_mid]; linarith [htmin_lt s0],
          by dsimp only [t_mid]; linarith [htmin_lt s0]⟩
      have hm_Q : m ∈ Q := by
        rw [hQ_eq]
        exact segment_subset_convexHull (Set.mem_range_self s0.1)
          (Set.mem_range_self (finNext s0.1))
          ⟨1 - t_mid, t_mid, by dsimp only [t_mid]; linarith [htmax_lt s0, htmin_lt s0],
            by dsimp only [t_mid]; linarith [htmin_pos s0, htmin_lt s0], by ring, rfl⟩
      let cQ := (1 / (b : ℝ)) • ∑ s : Fin b, q s
      have hcQ_intQ : cQ ∈ interior Q := by rw [hQ_eq]; exact hq_cyc.centroid_mem_interior hb3
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior m hm_intP
      let d := ‖cQ - m‖ + 1
      let lam := min (1 / 2 : ℝ) (η / (2 * d))
      have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
      have hlam_lt1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let O := (1 - lam) • m + lam • cQ
      refine ⟨O, hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : O - m = lam • (cQ - m) := by ext k; fin_cases k <;> (simp [O]; ring)
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
        have hle1 : lam ≤ η / (2 * d) := min_le_right _ _
        have hle2 : ‖cQ - m‖ < d := by dsimp only [d]; linarith
        have hmul : lam * d ≤ η / 2 := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
        nlinarith [norm_nonneg (cQ - m)]
      · rw [hQ_eq, hq_cyc.mem_interior_convexHull_iff hb3]
        intro s
        have hm_ge := (hq_cyc.mem_convexHull_iff hb3).mp (hQ_eq ▸ hm_Q) s
        have hcQ_pos := (hq_cyc.mem_interior_convexHull_iff hb3).mp (hQ_eq ▸ hcQ_intQ) s
        have hrew : O - q s = (1 - lam) • (m - q s) + lam • (cQ - q s) := by
          ext k; fin_cases k <;> (simp [O]; ring)
        rw [hrew, det2_add_right''', det2_smul_right''', det2_smul_right''']
        nlinarith
    obtain ⟨O, hO_intP, hO_intQ⟩ := hex_O
    have hO_P : O ∈ P := interior_subset hO_intP
    -- Step 2: Edge functionals `f ℓ` and minimizing points `pstar ℓ ∈ I_i`.
    let f (ℓ : Fin c) (x : Point) : ℝ := det2 (q (finNext (r ℓ)) - q (r ℓ)) (x - q (r ℓ))
    have hf_aff : ∀ (ℓ : Fin c) (u v : ℝ) (x y : Point), u + v = 1 →
        f ℓ (u • x + v • y) = u * f ℓ x + v * f ℓ y := fun ℓ u v x y huv ↦ by
      simp only [f, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        ((q (finNext (r ℓ)) 0 - q (r ℓ) 0) * (q (r ℓ) 1) -
          (q (finNext (r ℓ)) 1 - q (r ℓ) 1) * (q (r ℓ) 0)) * huv
    have hf_O_pos : ∀ ℓ : Fin c, 0 < f ℓ O := fun ℓ ↦
      (hq_cyc.mem_interior_convexHull_iff hb3).mp (hQ_eq ▸ hO_intQ) (r ℓ)
    have hf_Q_nonneg : ∀ (ℓ : Fin c) {x : Point}, x ∈ Q → 0 ≤ f ℓ x := fun ℓ x hx ↦
      (hq_cyc.mem_convexHull_iff hb3).mp (hQ_eq ▸ hx) (r ℓ)
    have hex_pstar : ∀ ℓ : Fin c, ∃ x ∈ I_i, f ℓ x < 0 ∧ ∀ y ∈ I_i, f ℓ x ≤ f ℓ y := by
      intro ℓ
      obtain ⟨x, hxI, hxmin⟩ := Finset.exists_min_image I_i (f ℓ) hIi_isl.nonempty
      refine ⟨x, hxI, ?_, hxmin⟩
      let sℓ := r_sub ℓ
      let t_mid := (tmin sℓ + tmax sℓ) / 2
      let m := (1 - t_mid) • q sℓ.1 + t_mid • q (finNext sℓ.1)
      have hm_intP : m ∈ interior P :=
        hint_Ioo sℓ t_mid ⟨by dsimp only [t_mid]; linarith [htmin_lt sℓ],
          by dsimp only [t_mid]; linarith [htmin_lt sℓ]⟩
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior m hm_intP
      let v := q (finNext (r ℓ)) - q (r ℓ)
      have hv_ne : v ≠ 0 := by
        intro h0
        have h1 := hq_cyc.injective hb3 (sub_eq_zero.mp h0)
        have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
        by_cases hl : (r ℓ).val + 1 < b
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · have : (r ℓ).val + 1 = b := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let n_out := pt (v 1) (-v 0)
      have hnout_norm : ‖n_out‖ = ‖v‖ := by
        have hsq : ‖n_out‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, Real.norm_eq_abs, n_out]; ring
        nlinarith [norm_nonneg n_out, norm_nonneg v]
      let z := m + (η / (2 * ‖v‖)) • n_out
      have hz_P : z ∈ P := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm]
        have : z - m = (η / (2 * ‖v‖)) • n_out := by simp [z]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnout_norm]
        have : η / (2 * ‖v‖) * ‖v‖ = η / 2 := by field_simp [hv_norm.ne']
        linarith))
      have hfm0 : f ℓ m = 0 := by
        simp only [f, m, sℓ, r_sub]
        have hrew : (1 - t_mid) • q (r ℓ) + t_mid • q (finNext (r ℓ)) - q (r ℓ) =
            t_mid • (q (finNext (r ℓ)) - q (r ℓ)) := by ext k; fin_cases k <;> (simp; ring)
        rw [hrew, det2_smul_right''', det2_self''', mul_zero]
      have hfz_neg : f ℓ z < 0 := by
        simp only [f]
        have hrew : z - q (r ℓ) = (m - q (r ℓ)) + (η / (2 * ‖v‖)) • n_out := by simp [z]; abel
        rw [hrew, det2_add_right''', det2_smul_right''']
        have hvn : det2 v n_out = - ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, Real.norm_eq_abs, det2_apply, n_out]; ring
        change f ℓ m + (η / (2 * ‖v‖)) * det2 v n_out < 0
        rw [hfm0, hvn, zero_add]
        nlinarith [show 0 < η / (2 * ‖v‖) by positivity, sq_pos_of_pos hv_norm]
      have hconv_ge : Convex ℝ {y : Point | f ℓ x ≤ f ℓ y} := by
        intro a ha b hb u w hu hw huw
        change f ℓ x ≤ f ℓ a at ha; change f ℓ x ≤ f ℓ b at hb
        change f ℓ x ≤ f ℓ (u • a + w • b)
        rw [hf_aff ℓ u w a b huw]
        have hsum : u * f ℓ x + w * f ℓ x = f ℓ x := by linear_combination (f ℓ x) * huw
        linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hw]
      have hle : f ℓ x ≤ f ℓ z := convexHull_min (fun y hy ↦ hxmin y hy) hconv_ge hz_P
      linarith
    choose pstar hpstar_in hpstar_neg hpstar_min using hex_pstar
    have hf_P_ge : ∀ (ℓ : Fin c) {x : Point}, x ∈ P → f ℓ (pstar ℓ) ≤ f ℓ x := fun ℓ x hx ↦ by
      have hconv_ge : Convex ℝ {y : Point | f ℓ (pstar ℓ) ≤ f ℓ y} := by
        intro a ha b hb u w hu hw huw
        change f ℓ (pstar ℓ) ≤ f ℓ a at ha; change f ℓ (pstar ℓ) ≤ f ℓ b at hb
        change f ℓ (pstar ℓ) ≤ f ℓ (u • a + w • b)
        rw [hf_aff ℓ u w a b huw]
        have hsum : u * f ℓ (pstar ℓ) + w * f ℓ (pstar ℓ) = f ℓ (pstar ℓ) := by
          linear_combination (f ℓ (pstar ℓ)) * huw
        linarith [mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hw]
      exact convexHull_min (fun y hy ↦ hpstar_min ℓ y hy) hconv_ge hx
    -- Step 3: Ray localization onto open hit edges of `Q`.
    have hray_loc : ∀ (ℓ : Fin c) {x : Point}, x ∈ P → f ℓ x < 0 →
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
          (1 - lam) • O + lam • x = (1 - t) • q (r ℓ) + t • q (finNext (r ℓ)) := by
      intro ℓ x hxP hfx_neg
      have hO_pos := hf_O_pos ℓ
      let lam := f ℓ O / (f ℓ O - f ℓ x)
      have hlam0 : 0 < lam := div_pos hO_pos (by linarith)
      have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let z := (1 - lam) • O + lam • x
      have hz_P : z ∈ P := (convex_convexHull ℝ _) hO_P hxP (by linarith) hlam0.le (by ring)
      have hfz0 : f ℓ z = 0 := by
        rw [hf_aff ℓ (1 - lam) lam O x (by ring)]
        dsimp only [lam]; field_simp [(show f ℓ O - f ℓ x ≠ 0 by linarith)]; ring
      have hv_ne : q (finNext (r ℓ)) - q (r ℓ) ≠ 0 := by
        intro h0
        have h1 := hq_cyc.injective hb3 (sub_eq_zero.mp h0)
        have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
        by_cases hl : (r ℓ).val + 1 < b
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · have : (r ℓ).val + 1 = b := by omega
          rw [this, Nat.mod_self] at hv; omega
      obtain ⟨t, ht⟩ := exists_smul_of_det2_eq_zero hv_ne hfz0
      have hz_eq : z = (1 - t) • q (r ℓ) + t • q (finNext (r ℓ)) := by
        have h1 : z = q (r ℓ) + t • (q (finNext (r ℓ)) - q (r ℓ)) := by rw [← ht]; abel
        rw [h1]; ext k; fin_cases k <;> (simp; ring)
      let sℓ := r_sub ℓ
      let uℓ := (1 - tmin sℓ) • q (r ℓ) + tmin sℓ • q (finNext (r ℓ))
      let vℓ := (1 - tmax sℓ) • q (r ℓ) + tmax sℓ • q (finNext (r ℓ))
      have huℓ_P : uℓ ∈ P := (hmem_Icc sℓ (tmin sℓ)
        ⟨(htmin_pos sℓ).le, (lt_trans (htmin_lt sℓ) (htmax_lt sℓ)).le⟩).mpr ⟨le_rfl,
          (htmin_lt sℓ).le⟩
      have hvℓ_P : vℓ ∈ P := (hmem_Icc sℓ (tmax sℓ)
        ⟨(lt_trans (htmin_pos sℓ) (htmin_lt sℓ)).le, (htmax_lt sℓ).le⟩).mpr ⟨(htmin_lt sℓ).le,
          le_rfl⟩
      have ht_pos : 0 < t := by
        by_contra hle; push Not at hle
        have hden : 0 < tmin sℓ - t := by linarith [htmin_pos sℓ]
        have hq_eq' : q (r ℓ) = (tmin sℓ / (tmin sℓ - t)) • z + (-t / (tmin sℓ - t)) • uℓ := by
          rw [hz_eq]; dsimp only [uℓ]
          ext k; fin_cases k
          · change q (r ℓ) 0 = (tmin sℓ / (tmin sℓ - t)) * ((1 - t) * q (r ℓ) 0 +
                t * q (finNext (r ℓ)) 0) + (-t / (tmin sℓ - t)) * ((1 - tmin sℓ) * q (r ℓ) 0 +
                tmin sℓ * q (finNext (r ℓ)) 0)
            field_simp [hden.ne']; ring
          · change q (r ℓ) 1 = (tmin sℓ / (tmin sℓ - t)) * ((1 - t) * q (r ℓ) 1 +
                t * q (finNext (r ℓ)) 1) + (-t / (tmin sℓ - t)) * ((1 - tmin sℓ) * q (r ℓ) 1 +
                tmin sℓ * q (finNext (r ℓ)) 1)
            field_simp [hden.ne']; ring
        apply hq_not_P (r ℓ); rw [hq_eq']
        exact (convex_convexHull ℝ _) hz_P huℓ_P (div_nonneg (htmin_pos sℓ).le hden.le)
          (div_nonneg (by linarith) hden.le) (by rw [← add_div, ← sub_eq_add_neg,
            div_self hden.ne'])
      have ht_lt1 : t < 1 := by
        by_contra hge; push Not at hge
        have hden : 0 < t - tmax sℓ := by linarith [htmax_lt sℓ]
        have hq_eq' : q (finNext (r ℓ)) =
            ((t - 1) / (t - tmax sℓ)) • vℓ + ((1 - tmax sℓ) / (t - tmax sℓ)) • z := by
          rw [hz_eq]; dsimp only [vℓ]
          ext k; fin_cases k
          · change q (finNext (r ℓ)) 0 = ((t - 1) / (t - tmax sℓ)) * ((1 - tmax sℓ) * q (r ℓ) 0 +
                tmax sℓ * q (finNext (r ℓ)) 0) + ((1 - tmax sℓ) / (t - tmax sℓ)) *
                ((1 - t) * q (r ℓ) 0 + t * q (finNext (r ℓ)) 0)
            field_simp [hden.ne']; ring
          · change q (finNext (r ℓ)) 1 = ((t - 1) / (t - tmax sℓ)) * ((1 - tmax sℓ) * q (r ℓ) 1 +
                tmax sℓ * q (finNext (r ℓ)) 1) + ((1 - tmax sℓ) / (t - tmax sℓ)) *
                ((1 - t) * q (r ℓ) 1 + t * q (finNext (r ℓ)) 1)
            field_simp [hden.ne']; ring
        apply hq_not_P (finNext (r ℓ)); rw [hq_eq']
        exact (convex_convexHull ℝ _) hvℓ_P hz_P (div_nonneg (by linarith) hden.le)
          (div_nonneg (by linarith [htmax_lt sℓ]) hden.le)
          (by rw [← add_div]; field_simp [hden.ne']; ring)
      exact ⟨t, ⟨ht_pos, ht_lt1⟩, lam, hlam0, hlam1, hz_eq⟩
    have hpstar_ne_O : ∀ ℓ : Fin c, pstar ℓ ≠ O := fun ℓ h ↦ by
      have := hf_O_pos ℓ; rw [← h] at this; linarith [hpstar_neg ℓ]
    have hpstar_pos_other : ∀ {ℓ m : Fin c}, m ≠ ℓ → 0 < f ℓ (pstar m) := by
      intro ℓ m hmℓ
      have hne0 : f ℓ (pstar m) ≠ 0 := fun h0 ↦ by
        have hv_ne : q (finNext (r ℓ)) - q (r ℓ) ≠ 0 := by
          intro h0v
          have h1 := hq_cyc.injective hb3 (sub_eq_zero.mp h0v)
          have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
          by_cases hl : (r ℓ).val + 1 < b
          · rw [Nat.mod_eq_of_lt hl] at hv; omega
          · have : (r ℓ).val + 1 = b := by omega
            rw [this, Nat.mod_self] at hv; omega
        obtain ⟨t, ht⟩ := exists_smul_of_det2_eq_zero hv_ne h0
        have hne1 : pstar m ≠ q (r ℓ) := fun h ↦
          hq_not_P (r ℓ) (h ▸ subset_convexHull ℝ _ (hpstar_in m))
        have hne2 : pstar m ≠ q (finNext (r ℓ)) := fun h ↦
          hq_not_P (finNext (r ℓ)) (h ▸ subset_convexHull ℝ _ (hpstar_in m))
        have hne3 : q (r ℓ) ≠ q (finNext (r ℓ)) := fun h ↦ hv_ne (sub_eq_zero.mpr h.symm)
        have hcol : Collinear ℝ ({pstar m, q (r ℓ), q (finNext (r ℓ))} : Set Point) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨q (r ℓ), q (finNext (r ℓ)) - q (r ℓ), fun x hx ↦ ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨t, by rw [vadd_eq_add, ← ht]; abel⟩
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
        exact inGeneralPosition_iff.mp hgp (pstar m) (hIi_isl.subset (hpstar_in m))
          (q (r ℓ)) (hIj_isl.subset (hq_in (r ℓ)))
          (q (finNext (r ℓ))) (hIj_isl.subset (hq_in (finNext (r ℓ))))
          hne1 hne2 hne3 hcol
      refine lt_of_le_of_ne (not_lt.mp fun hneg ↦ ?_) (Ne.symm hne0)
      obtain ⟨t₁, ⟨ht10, ht11⟩, lam₁, hlam10, _, hz1⟩ :=
        hray_loc ℓ (subset_convexHull ℝ _ (hpstar_in m)) hneg
      obtain ⟨t₂, ⟨ht20, ht21⟩, lam₂, hlam20, _, hz2⟩ :=
        hray_loc m (subset_convexHull ℝ _ (hpstar_in m)) (hpstar_neg m)
      let z₁ := (1 - t₁) • q (r ℓ) + t₁ • q (finNext (r ℓ))
      let z₂ := (1 - t₂) • q (r m) + t₂ • q (finNext (r m))
      have hz1_O : z₁ - O = lam₁ • (pstar m - O) := by
        dsimp only [z₁]; rw [← hz1]; ext k; fin_cases k <;> (simp; ring)
      have hz2_O : z₂ - O = lam₂ • (pstar m - O) := by
        dsimp only [z₂]; rw [← hz2]; ext k; fin_cases k <;> (simp; ring)
      have hfz1_0 : f ℓ z₁ = 0 := by
        simp only [f, z₁]
        have hrew : (1 - t₁) • q (r ℓ) + t₁ • q (finNext (r ℓ)) - q (r ℓ) =
            t₁ • (q (finNext (r ℓ)) - q (r ℓ)) := by ext k; fin_cases k <;> (simp; ring)
        rw [hrew, det2_smul_right''', det2_self''', mul_zero]
      have hfz2_0 : f m z₂ = 0 := by
        simp only [f, z₂]
        have hrew : (1 - t₂) • q (r m) + t₂ • q (finNext (r m)) - q (r m) =
            t₂ • (q (finNext (r m)) - q (r m)) := by ext k; fin_cases k <;> (simp; ring)
        rw [hrew, det2_smul_right''', det2_self''', mul_zero]
      have hz1_Q : z₁ ∈ Q := by
        rw [hQ_eq]
        exact segment_subset_convexHull (Set.mem_range_self (r ℓ))
          (Set.mem_range_self (finNext (r ℓ))) ⟨1 - t₁, t₁, by linarith, ht10.le, by ring, rfl⟩
      have hz2_Q : z₂ ∈ Q := by
        rw [hQ_eq]
        exact segment_subset_convexHull (Set.mem_range_self (r m))
          (Set.mem_range_self (finNext (r m))) ⟨1 - t₂, t₂, by linarith, ht20.le, by ring, rfl⟩
      have hlam_eq : lam₁ = lam₂ := by
        have h1 : f ℓ z₂ = (1 - lam₂ / lam₁) * f ℓ O + (lam₂ / lam₁) * f ℓ z₁ := by
          have hz2_comb : z₂ = (1 - lam₂ / lam₁) • O + (lam₂ / lam₁) • z₁ := by
            have : z₂ - O = (lam₂ / lam₁) • (z₁ - O) := by
              rw [hz1_O, hz2_O, smul_smul, div_mul_cancel₀ _ hlam10.ne']
            rw [← sub_eq_zero]
            have h' : z₂ - ((1 - lam₂ / lam₁) • O + (lam₂ / lam₁) • z₁) =
                (z₂ - O) - (lam₂ / lam₁) • (z₁ - O) := by ext k; fin_cases k <;> (simp; ring)
            rw [h', this, sub_self]
          rw [hz2_comb, hf_aff ℓ _ _ _ _ (by ring)]
        have h2 : f m z₁ = (1 - lam₁ / lam₂) * f m O + (lam₁ / lam₂) * f m z₂ := by
          have hz1_comb : z₁ = (1 - lam₁ / lam₂) • O + (lam₁ / lam₂) • z₂ := by
            have : z₁ - O = (lam₁ / lam₂) • (z₂ - O) := by
              rw [hz1_O, hz2_O, smul_smul, div_mul_cancel₀ _ hlam20.ne']
            rw [← sub_eq_zero]
            have h' : z₁ - ((1 - lam₁ / lam₂) • O + (lam₁ / lam₂) • z₂) =
                (z₁ - O) - (lam₁ / lam₂) • (z₂ - O) := by ext k; fin_cases k <;> (simp; ring)
            rw [h', this, sub_self]
          rw [hz1_comb, hf_aff m _ _ _ _ (by ring)]
        rw [hfz1_0, mul_zero, add_zero] at h1
        rw [hfz2_0, mul_zero, add_zero] at h2
        have hle1 : lam₂ / lam₁ ≤ 1 := by nlinarith [hf_Q_nonneg ℓ hz2_Q, hf_O_pos ℓ]
        have hle2 : lam₁ / lam₂ ≤ 1 := by nlinarith [hf_Q_nonneg m hz1_Q, hf_O_pos m]
        have := (div_le_one hlam10).mp hle1
        have := (div_le_one hlam20).mp hle2
        linarith
      have hz_eq : z₁ = z₂ := eq_of_sub_eq_zero
        (by rw [← sub_sub_sub_cancel_right z₁ z₂ O, hz1_O, hlam_eq, ← hz2_O, sub_self])
      have hlin : f ℓ z₂ = (1 - t₂) * f ℓ (q (r m)) + t₂ * f ℓ (q (finNext (r m))) :=
        hf_aff ℓ (1 - t₂) t₂ _ _ (by ring)
      rw [← hz_eq, hfz1_0] at hlin
      have hd1 := hq_cyc.edge_det2_nonneg (r ℓ) (r m)
      have hd2 := hq_cyc.edge_det2_nonneg (r ℓ) (finNext (r m))
      have hd10 : f ℓ (q (r m)) = 0 := by
        change 0 ≤ f ℓ (q (r m)) at hd1; change 0 ≤ f ℓ (q (finNext (r m))) at hd2; nlinarith
      have hd20 : f ℓ (q (finNext (r m))) = 0 := by
        change 0 ≤ f ℓ (q (r m)) at hd1; change 0 ≤ f ℓ (q (finNext (r m))) at hd2; nlinarith
      have hrm_ne : r m ≠ r ℓ := fun h ↦ hmℓ (r.injective h)
      have hrm_eq : r m = finNext (r ℓ) := by
        by_contra hne
        have := hq_cyc.edge_det2_pos (r ℓ) (r m) hrm_ne hne
        change 0 < f ℓ (q (r m)) at this; linarith
      have hnrm : finNext (r m) = r ℓ ∨ finNext (r m) = finNext (r ℓ) := by
        by_contra hne; push Not at hne
        have := hq_cyc.edge_det2_pos (r ℓ) (finNext (r m)) hne.1 hne.2
        change 0 < f ℓ (q (finNext (r m))) at this; linarith
      have hval_rm : (r m).val = ((r ℓ).val + 1) % b := congr_arg Fin.val hrm_eq
      rcases hnrm with h1 | h2
      · have hv1 := congr_arg Fin.val h1; simp only [finNext_eq, hval_rm] at hv1
        have : (((r ℓ).val + 1) % b + 1) % b = ((r ℓ).val + 2) % b := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this] at hv1
        have hrℓlt := (r ℓ).isLt
        by_cases hlt2 : (r ℓ).val + 2 < b
        · rw [Nat.mod_eq_of_lt hlt2] at hv1; omega
        · have : (r ℓ).val + 2 = b ∨ (r ℓ).val + 2 = b + 1 := by omega
          rcases this with h | h
          · rw [h, Nat.mod_self] at hv1; omega
          · rw [h, show b + 1 = 1 + b by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hv1; omega
      · have hv2 := congr_arg Fin.val h2; simp only [finNext_eq] at hv2
        have hne_fn : ((r m).val + 1) % b ≠ (r m).val := by
          have hrmlt := (r m).isLt
          by_cases hl : (r m).val + 1 < b
          · rw [Nat.mod_eq_of_lt hl]; omega
          · have : (r m).val + 1 = b := by omega
            rw [this, Nat.mod_self]; omega
        exact hne_fn (hv2.trans hval_rm.symm)
    have hcard_le : c ≤ optPartition S col :=
      card_hit_edges_le_optPartition hL hi hij hj hIi_isl hIj_isl hb3 hq_cyc hq_in hQ_eq
        hq_not_cov hq_not_P hc2 r hO_intP hO_intQ hpstar_in hpstar_neg hf_P_ge hray_loc
        hpstar_ne_O hpstar_pos_other
    omega

end Papers.arxiv_2402_13340
