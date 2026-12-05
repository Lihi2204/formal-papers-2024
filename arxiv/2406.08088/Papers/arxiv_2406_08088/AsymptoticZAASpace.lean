module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08088.AsymptoticZAA

/-!
# Banach Spaces $\mathbb{Z}C_0(\mathbb{R}^+; E)$ and $\mathbb{Z}AAA(\mathbb{R}^+; E)$

This module formalizes the Banach space and Banach algebra structures on half-line vanishing
piecewise continuous functions $\mathbb{Z}C_0(\mathbb{R}^+; E)$ and bounded asymptotically
$\mathbb{Z}$-almost automorphic functions $\mathbb{Z}AAA(\mathbb{R}^+; E)$ from Section 3.2 of
Chávez and Quiñones Huatangari (2025, `arXiv:2406.08088`) under standard Lean axioms:

1. **Banach space $\mathbb{Z}C_0(\mathbb{R}^+; E)$ (`VanishingPCZSpace`)**:
   Supremum-normed space structure, zero-extension API to $\mathbb{R}$, and completeness when $E$
   is complete (`VanishingPCZSpace.instCompleteSpace`).
2. **Banach space and Banach algebra $\mathbb{Z}AAA(\mathbb{R}^+; E)$ (`BoundedZAAA`)**:
   Supremum-normed space, unital normed ring, commutative normed ring, and normed algebra
   structures (`thm0001`).
3. **Direct-sum decomposition and completeness (`PropiZAA(1)` and `PropiZAA(6)`)**:
   The topological linear isomorphism
   $\mathbb{Z}AA(\mathbb{R}; E) \oplus \mathbb{Z}C_0(\mathbb{R}^+; E) \simeq_L
   \mathbb{Z}AAA(\mathbb{R}^+; E)$ (`zaaaDecompEquiv`) and completeness of `BoundedZAAA E`
   (`BoundedZAAA.instCompleteSpace`, `completeSpace_boundedZAAA`).
-/

public section

namespace Papers.arxiv_2406_08088

open Filter Set Topology AlmostAutomorphic

/-! ### Banach Space `VanishingPCZSpace` and Banach Algebra `BoundedZAAA` -/

section BanachSpaces

private noncomputable def extendZeroNonneg {E : Type*} [Zero E] (f : ℝ → E) (t : ℝ) : E :=
  if 0 ≤ t then f t else 0

private lemma isPiecewiseContinuousZ_extendZeroNonneg {E : Type*} [TopologicalSpace E] [Zero E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousZNonneg f) :
    IsPiecewiseContinuousZ (extendZeroNonneg f) := by
  rw [isPiecewiseContinuousZ_iff]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain hm | hm := le_or_gt (0 : ℤ) m
    · have hm_eq : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
      rw [← hm_eq, Int.cast_natCast]
      exact ((isPiecewiseContinuousZNonneg_iff.mp hf).1 m.toNat).congr fun t ht ↦ by
        simp [extendZeroNonneg, (Nat.cast_nonneg m.toNat).trans ht.1]
    · refine continuousOn_const (c := (0 : E)).congr fun t ht ↦ ?_
      have ht0 : ¬(0 ≤ t) := by
        have hm1 : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hm
        linarith [ht.2]
      simp [extendZeroNonneg, ht0]
  · obtain hm | hm := le_or_gt (1 : ℤ) m
    · have hm_eq : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have hn1 : 1 ≤ m.toNat := by omega
      obtain ⟨l, hl⟩ := (isPiecewiseContinuousZNonneg_iff.mp hf).2 m.toNat hn1
      rw [← hm_eq, Int.cast_natCast]
      refine ⟨l, hl.congr' ?_⟩
      have hpos : (0 : ℝ) < (m.toNat : ℝ) := Nat.cast_pos.mpr (by omega)
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
      simp [extendZeroNonneg, ht.1.le]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ico_mem_nhdsLT (by linarith : (m : ℝ) - 1 < (m : ℝ))] with t ht
      have ht0 : ¬(0 ≤ t) := by
        have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
        linarith [ht.2]
      simp [extendZeroNonneg, ht0]

/-- The Banach space `ℤC₀(ℝ⁺; E)` of piecewise continuous functions on `[0, ∞)` vanishing at
`+∞`, endowed with the supremum norm. -/
structure VanishingPCZSpace (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying function on `[0, ∞)`. -/
  toFun : Set.Ici (0 : ℝ) → E
  /-- Piecewise continuity on `[n, n + 1)` and convergence to `0` as `t → +∞`. -/
  vanishingPCZ' : IsVanishingPCZ (fun t : ℝ ↦ if ht : 0 ≤ t then toFun ⟨t, ht⟩ else 0)

namespace VanishingPCZSpace

section GroupAndNorm

variable {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (VanishingPCZSpace E) (Set.Ici (0 : ℝ)) E where
  coe h := h.toFun
  coe_injective h₁ h₂ eq := by obtain ⟨_, _⟩ := h₁; obtain ⟨_, _⟩ := h₂; congr

@[ext]
theorem ext {h₁ h₂ : VanishingPCZSpace E} (h : ∀ t : Set.Ici (0 : ℝ), h₁ t = h₂ t) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ h

/-- Canonical extension of `h : VanishingPCZSpace E` to `ℝ` by `0` on `(-∞, 0)`. -/
noncomputable def extendZero (h : VanishingPCZSpace E) (t : ℝ) : E :=
  if ht : 0 ≤ t then h ⟨t, ht⟩ else 0

@[simp]
theorem extendZero_of_nonneg (h : VanishingPCZSpace E) {t : ℝ} (ht : 0 ≤ t) :
    h.extendZero t = h ⟨t, ht⟩ := by
  rw [extendZero]; split_ifs; rfl

@[simp]
theorem extendZero_of_neg (h : VanishingPCZSpace E) {t : ℝ} (ht : t < 0) :
    h.extendZero t = 0 := by
  rw [extendZero]
  split_ifs with h'
  · exact absurd h' (not_le.mpr ht)
  · rfl

@[simp]
theorem extendZero_coe (h : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    h.extendZero t.1 = h t :=
  extendZero_of_nonneg h (Set.mem_Ici.mp t.2)

theorem isVanishingPCZ_extendZero (h : VanishingPCZSpace E) : IsVanishingPCZ h.extendZero :=
  h.vanishingPCZ'

private lemma vanishingPCZ_of_extendZero (φ : Set.Ici (0 : ℝ) → E) {ψ : ℝ → E}
    (hψ : IsVanishingPCZ ψ) (hφψ : ∀ t : Set.Ici (0 : ℝ), φ t = ψ t.1) :
    IsVanishingPCZ (fun t : ℝ ↦ if ht : 0 ≤ t then φ ⟨t, ht⟩ else 0) :=
  isVanishingPCZ_iff.mpr
    ⟨hψ.isPiecewiseContinuousZNonneg.congr fun t ht ↦ by simp [ht, hφψ ⟨t, ht⟩],
     hψ.tendsto_atTop.congr' <| by
       filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
       simp [ht, hφψ ⟨t, ht⟩]⟩

theorem bddAbove_norm (h : VanishingPCZSpace E) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ ‖h t‖) := by
  obtain ⟨M, _, hM⟩ := h.isVanishingPCZ_extendZero.exists_norm_le_nonneg
  exact ⟨M, by rintro _ ⟨t, rfl⟩; simpa [extendZero_coe] using hM t.1 (Set.mem_Ici.mp t.2)⟩

theorem exists_norm_le (h : VanishingPCZSpace E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Set.Ici (0 : ℝ), ‖h t‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := h.isVanishingPCZ_extendZero.exists_norm_le_nonneg
  exact ⟨M, hM0, fun t ↦ by simpa [extendZero_coe] using hM t.1 (Set.mem_Ici.mp t.2)⟩

/-- Construct an element of `VanishingPCZSpace E` from a function `h : ℝ → E` in `ℤC₀(ℝ⁺; E)`. -/
@[expose] def ofIsVanishingPCZ {h : ℝ → E} (hh : IsVanishingPCZ h) : VanishingPCZSpace E where
  toFun t := h t.1
  vanishingPCZ' := by exact vanishingPCZ_of_extendZero (fun t ↦ h t.1) hh fun _ ↦ rfl

@[simp]
theorem ofIsVanishingPCZ_apply {h : ℝ → E} (hh : IsVanishingPCZ h) (t : Set.Ici (0 : ℝ)) :
    ofIsVanishingPCZ hh t = h t.1 := rfl

instance instZero : Zero (VanishingPCZSpace E) := ⟨ofIsVanishingPCZ isVanishingPCZ_zero⟩
@[simp] theorem zero_apply (t : Set.Ici (0 : ℝ)) : (0 : VanishingPCZSpace E) t = 0 := rfl

noncomputable instance instAdd : Add (VanishingPCZSpace E) where
  add h₁ h₂ := ⟨fun t ↦ h₁ t + h₂ t, by
    exact vanishingPCZ_of_extendZero (fun t ↦ h₁ t + h₂ t)
      (h₁.isVanishingPCZ_extendZero.add h₂.isVanishingPCZ_extendZero)
      fun t ↦ by simp⟩

@[simp] theorem add_apply (h₁ h₂ : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    (h₁ + h₂) t = h₁ t + h₂ t := rfl

noncomputable instance instNeg : Neg (VanishingPCZSpace E) where
  neg h := ⟨fun t ↦ -h t, by
    exact vanishingPCZ_of_extendZero (fun t ↦ -h t) h.isVanishingPCZ_extendZero.neg
      fun t ↦ by simp⟩

@[simp] theorem neg_apply (h : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) : (-h) t = -h t := rfl

noncomputable instance instSub : Sub (VanishingPCZSpace E) where
  sub h₁ h₂ := ⟨fun t ↦ h₁ t - h₂ t, by
    exact vanishingPCZ_of_extendZero (fun t ↦ h₁ t - h₂ t)
      (h₁.isVanishingPCZ_extendZero.sub h₂.isVanishingPCZ_extendZero)
      fun t ↦ by simp⟩

@[simp] theorem sub_apply (h₁ h₂ : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    (h₁ - h₂) t = h₁ t - h₂ t := rfl

noncomputable instance instSMulNat : SMul ℕ (VanishingPCZSpace E) where
  smul n h := ⟨fun t ↦ n • h t, by
    exact vanishingPCZ_of_extendZero (fun t ↦ n • h t) (h.isVanishingPCZ_extendZero.nsmul n)
      fun t ↦ by simp⟩

@[simp] theorem nsmul_apply (n : ℕ) (h : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    (n • h) t = n • h t := rfl

noncomputable instance instSMulInt : SMul ℤ (VanishingPCZSpace E) where
  smul n h := ⟨fun t ↦ n • h t, by
    exact vanishingPCZ_of_extendZero (fun t ↦ n • h t) (h.isVanishingPCZ_extendZero.zsmul n)
      fun t ↦ by simp⟩

@[simp] theorem zsmul_apply (n : ℤ) (h : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    (n • h) t = n • h t := rfl

noncomputable instance instAddCommGroup : AddCommGroup (VanishingPCZSpace E) :=
  DFunLike.coe_injective.addCommGroup (⇑) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (VanishingPCZSpace E) where
  __ := instAddCommGroup
  norm h := ⨆ t : Set.Ici (0 : ℝ), ‖h t‖
  dist h₁ h₂ := ⨆ t : Set.Ici (0 : ℝ), ‖(h₁ - h₂) t‖
  dist_self h := le_antisymm (ciSup_le fun _ ↦ by simp)
    ((norm_nonneg ((h - h) ⟨0, le_rfl⟩)).trans (le_ciSup (h - h).bddAbove_norm ⟨0, le_rfl⟩))
  dist_comm h₁ h₂ := congr_arg iSup (funext fun t ↦ by simp [norm_sub_rev])
  dist_triangle h₁ h₂ h₃ := ciSup_le fun t ↦ calc
    ‖(h₁ - h₃) t‖ = ‖(h₁ - h₂) t + (h₂ - h₃) t‖ := by simp [sub_add_sub_cancel]
    _ ≤ ‖(h₁ - h₂) t‖ + ‖(h₂ - h₃) t‖ := norm_add_le _ _
    _ ≤ (⨆ s, ‖(h₁ - h₂) s‖) + (⨆ s, ‖(h₂ - h₃) s‖) :=
        add_le_add (le_ciSup (h₁ - h₂).bddAbove_norm t) (le_ciSup (h₂ - h₃).bddAbove_norm t)
  eq_of_dist_eq_zero {h₁ h₂} hdist := by
    ext t
    rw [← sub_eq_zero, ← norm_le_zero_iff, ← sub_apply]
    exact (le_ciSup (h₁ - h₂).bddAbove_norm t).trans hdist.le
  dist_eq h₁ h₂ := congr_arg iSup (funext fun t ↦ by
    rw [sub_apply, norm_sub_rev, ← sub_apply, sub_eq_add_neg, add_comm])

theorem norm_def (h : VanishingPCZSpace E) : ‖h‖ = ⨆ t : Set.Ici (0 : ℝ), ‖h t‖ := by rfl

theorem norm_coe_le_norm (h : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) : ‖h t‖ ≤ ‖h‖ :=
  le_ciSup h.bddAbove_norm t

theorem norm_le {h : VanishingPCZSpace E} {C : ℝ} : ‖h‖ ≤ C ↔ ∀ t : Set.Ici (0 : ℝ), ‖h t‖ ≤ C :=
  ⟨fun hC t ↦ (h.norm_coe_le_norm t).trans hC, fun hC ↦ ciSup_le hC⟩

theorem dist_coe_le_dist (h₁ h₂ : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    dist (h₁ t) (h₂ t) ≤ dist h₁ h₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (h₁ - h₂).norm_coe_le_norm t

theorem dist_le {h₁ h₂ : VanishingPCZSpace E} {C : ℝ} :
    dist h₁ h₂ ≤ C ↔ ∀ t : Set.Ici (0 : ℝ), dist (h₁ t) (h₂ t) ≤ C := by
  rw [dist_eq_norm, norm_le]
  exact forall_congr' fun t ↦ by rw [sub_apply, dist_eq_norm]

end GroupAndNorm

section ModuleAndComplete

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

noncomputable instance instSMul : SMul 𝕜 (VanishingPCZSpace E) where
  smul c h := ⟨fun t ↦ c • h t, by
    exact vanishingPCZ_of_extendZero (fun t ↦ c • h t)
      (IsVanishingPCZ.smul c h.isVanishingPCZ_extendZero)
      fun t ↦ by simp⟩

@[simp] theorem smul_apply (c : 𝕜) (h : VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    (c • h) t = c • h t := rfl

noncomputable instance instModule : Module 𝕜 (VanishingPCZSpace E) :=
  Function.Injective.module 𝕜 ⟨⟨(⇑), rfl⟩, fun _ _ ↦ rfl⟩ DFunLike.coe_injective
    (fun _ _ ↦ rfl)

noncomputable instance instNormedSpace : NormedSpace 𝕜 (VanishingPCZSpace E) where
  norm_smul_le c h := norm_le.mpr fun t ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) (norm_nonneg c)

instance instCompleteSpace [CompleteSpace E] : CompleteSpace (VanishingPCZSpace E) :=
  Metric.complete_of_cauchySeq_tendsto fun (u : ℕ → VanishingPCZSpace E) (hu : CauchySeq u) ↦ by
    rcases cauchySeq_iff_le_tendsto_0.mp hu with ⟨b, hb0, hb_bound, hb_lim⟩
    have hu_pt : ∀ t : Set.Ici (0 : ℝ), CauchySeq (fun n ↦ u n t) := fun t ↦
      cauchySeq_iff_le_tendsto_0.mpr
        ⟨b, hb0, fun n m N hn hm ↦ (dist_coe_le_dist _ _ t).trans (hb_bound n m N hn hm), hb_lim⟩
    choose g hg using fun t ↦ cauchySeq_tendsto_of_complete (hu_pt t)
    have hg_bdd : ∀ t : Set.Ici (0 : ℝ), ∀ N : ℕ, dist (u N t) (g t) ≤ b N := fun t N ↦
      le_of_tendsto (tendsto_const_nhds.dist (hg t))
        (eventually_atTop.mpr ⟨N, fun m hm ↦
          (dist_coe_le_dist _ _ t).trans (hb_bound N m N le_rfl hm)⟩)
    let gExt : ℝ → E := fun t ↦ if ht : 0 ≤ t then g ⟨t, ht⟩ else 0
    have hg_unif : TendstoUniformly (fun n t ↦ (u n).extendZero t) gExt atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ((tendsto_order.mp hb_lim).2 ε hε).mono
        fun n hn t ↦ by
          by_cases ht : 0 ≤ t
          · have h2 : gExt t = g ⟨t, ht⟩ := by dsimp [gExt]; split_ifs; rfl
            rw [extendZero_of_nonneg _ ht, h2, dist_comm]
            exact (hg_bdd ⟨t, ht⟩ n).trans_lt hn
          · simp [extendZero, gExt, ht, hε]
    have hg_pc : IsPiecewiseContinuousZNonneg gExt := by
      refine isPiecewiseContinuousZNonneg_iff.mpr ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
      · exact hg_unif.tendstoUniformlyOn.continuousOn (Frequently.of_forall fun n ↦
          (isPiecewiseContinuousZNonneg_iff.mp
            (u n).isVanishingPCZ_extendZero.isPiecewiseContinuousZNonneg).1 m)
      · have hpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlim_m : Tendsto gExt (𝓝[<] (m : ℝ))
            (𝓝 (leftLimit (extendZeroNonneg gExt) (m : ℤ))) := by
          let F : ℕ → BoundedPCZ E := fun k ↦
            ⟨extendZeroNonneg (u k).extendZero,
              isPiecewiseContinuousZ_extendZeroNonneg
                (u k).isVanishingPCZ_extendZero.isPiecewiseContinuousZNonneg,
              isBounded_iff_forall_norm_le.mpr
                ⟨Classical.choose (u k).exists_norm_le, by
                  rintro _ ⟨t, rfl⟩
                  by_cases ht : 0 ≤ t
                  · simp only [extendZeroNonneg, ite_eq_left_iff.mpr (fun h' ↦ absurd ht h'),
                      extendZero_of_nonneg _ ht]
                    exact (Classical.choose_spec (u k).exists_norm_le).2 ⟨t, ht⟩
                  · simp only [extendZeroNonneg, ite_eq_right_iff.mpr (fun h' ↦ absurd h' ht),
                      norm_zero]
                    exact (Classical.choose_spec (u k).exists_norm_le).1⟩⟩
          have hFk_apply : ∀ k, (F k : ℝ → E) = extendZeroNonneg (u k).extendZero := fun _ ↦ rfl
          have hF_cau : CauchySeq F := cauchySeq_iff_le_tendsto_0.mpr
            ⟨b, hb0, fun k j N hk hj ↦ ciSup_le fun t ↦ by
              rw [BoundedPCZ.sub_apply, hFk_apply, hFk_apply]
              by_cases ht : 0 ≤ t
              · simp only [extendZeroNonneg, ite_eq_left_iff.mpr (fun h' ↦ absurd ht h'),
                  extendZero_of_nonneg _ ht]
                rw [← dist_eq_norm]
                exact (dist_coe_le_dist _ _ ⟨t, ht⟩).trans (hb_bound k j N hk hj)
              · simp [extendZeroNonneg, ht, hb0],
             hb_lim⟩
          obtain ⟨F₀, hF₀⟩ := cauchySeq_tendsto_of_complete hF_cau
          have hF₀_eq : (F₀ : ℝ → E) = extendZeroNonneg gExt := by
            ext t
            have hpt_F : Tendsto (fun k ↦ F k t) atTop (𝓝 (F₀ t)) :=
              tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
                (fun k ↦ BoundedPCZ.dist_coe_le_dist _ _ t)
                (tendsto_iff_dist_tendsto_zero.mp hF₀))
            simp_rw [hFk_apply] at hpt_F
            by_cases ht : 0 ≤ t
            · have hgt : extendZeroNonneg gExt t = g ⟨t, ht⟩ := by
                dsimp [extendZeroNonneg, gExt]; split_ifs; rfl
              rw [hgt]
              exact tendsto_nhds_unique hpt_F (by
                simpa [extendZeroNonneg, ht, extendZero_of_nonneg _ ht] using hg ⟨t, ht⟩)
            · have hpt_0 :
                  Tendsto (fun k ↦ extendZeroNonneg (u k).extendZero t) atTop (𝓝 (0 : E)) := by
                simp [extendZeroNonneg, ht]
              rw [tendsto_nhds_unique hpt_F hpt_0]
              simp [extendZeroNonneg, ht]
          have hlim_F₀ := tendsto_leftLimit F₀.piecewiseContinuousZ (m : ℤ)
          rw [hF₀_eq] at hlim_F₀
          refine hlim_F₀.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
          simp [extendZeroNonneg, ht.1.le]
        exact ⟨_, hlim_m⟩
    have hg_zero : Tendsto gExt atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := ((tendsto_order.mp hb_lim).2 (ε / 2) (half_pos hε)).exists
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        Metric.tendsto_nhds.mp (u k).isVanishingPCZ_extendZero.tendsto_atTop
          (ε / 2) (half_pos hε)] with t ht0 htk
      have h1 : dist (gExt t) ((u k).extendZero t) < ε / 2 := by
        have hg1 : gExt t = g ⟨t, ht0⟩ := dite_eq_left ht0
        rw [hg1, extendZero_of_nonneg _ ht0, dist_comm]
        exact (hg_bdd ⟨t, ht0⟩ k).trans_lt hk
      exact (dist_triangle (gExt t) ((u k).extendZero t) 0).trans_lt
        ((add_lt_add h1 htk).trans_eq (add_halves ε))
    refine ⟨⟨g, isVanishingPCZ_iff.mpr ⟨hg_pc, hg_zero⟩⟩, tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ dist_le.mpr fun t ↦ hg_bdd t N) hb_lim)⟩

end ModuleAndComplete

end VanishingPCZSpace

/-- The Banach space and Banach algebra `BoundedZAAA E` of bounded asymptotically `ℤ`-almost
automorphic functions on `[0, ∞)`, endowed with the supremum norm. -/
structure BoundedZAAA (E : Type*) [NormedAddCommGroup E] where
  /-- Underlying function on `[0, ∞)`. -/
  toFun : Set.Ici (0 : ℝ) → E
  /-- Existence of a bounded `ℤ`-almost automorphic and vanishing piecewise continuous
  decomposition on `[0, ∞)`. -/
  decomp' : ∃ g h : ℝ → E, IsBoundedZAlmostAutomorphic g ∧ IsVanishingPCZ h ∧
    ∀ t : Set.Ici (0 : ℝ), toFun t = g t.1 + h t.1

namespace BoundedZAAA

section AddGroupAndNorm

variable {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (BoundedZAAA E) (Set.Ici (0 : ℝ)) E where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g; congr

@[ext]
theorem ext {f g : BoundedZAAA E} (h : ∀ t : Set.Ici (0 : ℝ), f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Canonical extension of `f : BoundedZAAA E` to `ℝ`, constant on `(-∞, 0]`. -/
def extendConst (f : BoundedZAAA E) (t : ℝ) : E :=
  f ⟨max t 0, le_max_right t 0⟩

@[simp]
theorem extendConst_of_nonneg (f : BoundedZAAA E) {t : ℝ} (ht : 0 ≤ t) :
    f.extendConst t = f ⟨t, ht⟩ := by simp [extendConst, max_eq_left ht]

@[simp]
theorem extendConst_coe (f : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    f.extendConst t.1 = f t :=
  extendConst_of_nonneg f (Set.mem_Ici.mp t.2)

theorem isBoundedAsymptoticallyZAlmostAutomorphic_extendConst (f : BoundedZAAA E) :
    IsBoundedAsymptoticallyZAlmostAutomorphic f.extendConst :=
  let ⟨g, h, hg, hh, hfg⟩ := f.decomp'
  isBoundedAsymptoticallyZAlmostAutomorphic_iff.mpr
    ⟨g, h, hg, hh, fun t ht ↦ by rw [extendConst_of_nonneg f ht]; exact hfg ⟨t, ht⟩⟩

/-- Construct an element of `BoundedZAAA E` from a bounded asymptotically `ℤ`-almost automorphic
function `f : ℝ → E`. -/
@[expose] def ofIsBoundedAsymptoticallyZAlmostAutomorphic {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) : BoundedZAAA E where
  toFun t := f t.1
  decomp' :=
    let ⟨g, h, hg, hh, hfg⟩ := isBoundedAsymptoticallyZAlmostAutomorphic_iff.mp hf
    ⟨g, h, hg, hh, fun t ↦ hfg t.1 t.2⟩

@[simp]
theorem ofIsBoundedAsymptoticallyZAlmostAutomorphic_apply {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) (t : Set.Ici (0 : ℝ)) :
    ofIsBoundedAsymptoticallyZAlmostAutomorphic hf t = f t.1 := rfl

theorem bddAbove_norm (f : BoundedZAAA E) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ ‖f t‖) := by
  obtain ⟨M, _, hM⟩ := f.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst.exists_norm_le_nonneg
  exact ⟨M, by rintro _ ⟨t, rfl⟩; simpa [extendConst_of_nonneg f t.2] using hM t.1 t.2⟩

/-- Constant function in `BoundedZAAA E`. -/
@[expose] def const (c : E) : BoundedZAAA E :=
  ofIsBoundedAsymptoticallyZAlmostAutomorphic (isBoundedAsymptoticallyZAlmostAutomorphic_const c)

@[simp] theorem const_apply (c : E) (t : Set.Ici (0 : ℝ)) : const c t = c := rfl

instance instZero : Zero (BoundedZAAA E) := ⟨const 0⟩
@[simp] theorem zero_apply (t : Set.Ici (0 : ℝ)) : (0 : BoundedZAAA E) t = 0 := rfl

instance instAdd : Add (BoundedZAAA E) where
  add f₁ f₂ := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    (f₁.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst.add
      f₂.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst)
@[simp] theorem add_apply (f₁ f₂ : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    (f₁ + f₂) t = f₁ t + f₂ t := by simp [HAdd.hAdd, Add.add, extendConst, max_eq_left t.2]

instance instNeg : Neg (BoundedZAAA E) where
  neg f := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    f.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst.neg
@[simp] theorem neg_apply (f : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) : (-f) t = -f t := by
  simp [Neg.neg, extendConst, max_eq_left t.2]

instance instSub : Sub (BoundedZAAA E) where
  sub f₁ f₂ := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    (f₁.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst.sub
      f₂.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst)
@[simp] theorem sub_apply (f₁ f₂ : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    (f₁ - f₂) t = f₁ t - f₂ t := by simp [HSub.hSub, Sub.sub, extendConst, max_eq_left t.2]

private lemma isZAlmostAutomorphic_const_smul {α : Type*} [SMul α E] [ContinuousConstSMul α E]
    (c : α) {g : ℝ → E} (hg : IsZAlmostAutomorphic g) :
    IsZAlmostAutomorphic (c • g) :=
  isZAlmostAutomorphic_iff.mpr
    ⟨isPiecewiseContinuousZ_iff.mpr
      ⟨fun m ↦ ((isPiecewiseContinuousZ_iff.mp hg.isPiecewiseContinuousZ).1 m).const_smul c,
       fun m ↦ ⟨c • leftLimit g m,
         (tendsto_leftLimit hg.isPiecewiseContinuousZ m).const_smul c⟩⟩,
     fun s' ↦ let ⟨φ, hφ, gt, hlim⟩ := (isZAlmostAutomorphic_iff.mp hg).2 s'
       ⟨φ, hφ, c • gt, fun t ↦
         ⟨by simpa using (hlim t).1.const_smul c, by simpa using (hlim t).2.const_smul c⟩⟩⟩

/-- Natural-number scalar multiple of a bounded asymptotically `ℤ`-almost automorphic function. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_nsmul (n : ℕ) {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (n • f) := by
  obtain ⟨g, h, hg, hh, hfg⟩ := isBoundedAsymptoticallyZAlmostAutomorphic_iff.mp hf
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  have hgn : IsBoundedZAlmostAutomorphic (n • g) :=
    isBoundedZAlmostAutomorphic_iff.mpr
      ⟨isZAlmostAutomorphic_const_smul n hg.isZAlmostAutomorphic,
       isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) * max Mg 0, by
         rintro _ ⟨t, rfl⟩
         exact (norm_nsmul_le : ‖n • g t‖ ≤ (n : ℝ) * ‖g t‖).trans (mul_le_mul_of_nonneg_left
           ((hMg _ ⟨t, rfl⟩).trans (le_max_left Mg 0)) (Nat.cast_nonneg n))⟩⟩
  exact isBoundedAsymptoticallyZAlmostAutomorphic_iff.mpr
    ⟨n • g, n • h, hgn, hh.nsmul n, fun t ht ↦ by simp [hfg t ht, smul_add]⟩

/-- Integer scalar multiple of a bounded asymptotically `ℤ`-almost automorphic function. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_zsmul (n : ℤ) {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    IsBoundedAsymptoticallyZAlmostAutomorphic (n • f) := by
  obtain ⟨g, h, hg, hh, hfg⟩ := isBoundedAsymptoticallyZAlmostAutomorphic_iff.mp hf
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.mp hg.isBounded_range
  have hgn : IsBoundedZAlmostAutomorphic (n • g) :=
    isBoundedZAlmostAutomorphic_iff.mpr
      ⟨isZAlmostAutomorphic_const_smul n hg.isZAlmostAutomorphic,
       isBounded_iff_forall_norm_le.mpr ⟨|(n : ℝ)| * max Mg 0, by
         rintro _ ⟨t, rfl⟩
         exact (norm_zsmul_le n (g t)).trans (mul_le_mul_of_nonneg_left
           ((hMg _ ⟨t, rfl⟩).trans (le_max_left Mg 0)) (abs_nonneg _))⟩⟩
  exact isBoundedAsymptoticallyZAlmostAutomorphic_iff.mpr
    ⟨n • g, n • h, hgn, hh.zsmul n, fun t ht ↦ by simp [hfg t ht, smul_add]⟩

noncomputable instance instSMulNat : SMul ℕ (BoundedZAAA E) where
  smul n f := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    (isBoundedAsymptoticallyZAlmostAutomorphic_nsmul n
      f.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst)
@[simp] theorem nsmul_apply (n : ℕ) (f : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    (n • f) t = n • f t := by
  change (n • f.extendConst) t.1 = n • f t; simp [extendConst, max_eq_left t.2]

noncomputable instance instSMulInt : SMul ℤ (BoundedZAAA E) where
  smul n f := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    (isBoundedAsymptoticallyZAlmostAutomorphic_zsmul n
      f.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst)
@[simp] theorem zsmul_apply (n : ℤ) (f : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    (n • f) t = n • f t := by
  change (n • f.extendConst) t.1 = n • f t; simp [extendConst, max_eq_left t.2]

noncomputable instance instAddCommGroup : AddCommGroup (BoundedZAAA E) :=
  DFunLike.coe_injective.addCommGroup (⇑) rfl (fun _ _ ↦ funext (add_apply _ _))
    (fun _ ↦ funext (neg_apply _)) (fun _ _ ↦ funext (sub_apply _ _))
    (fun _ _ ↦ funext (nsmul_apply _ _)) (fun _ _ ↦ funext (zsmul_apply _ _))

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedZAAA E) where
  __ := instAddCommGroup
  norm f := ⨆ t : Set.Ici (0 : ℝ), ‖f t‖
  dist f₁ f₂ := ⨆ t : Set.Ici (0 : ℝ), ‖(f₁ - f₂) t‖
  dist_self f := le_antisymm (ciSup_le fun _ ↦ by simp)
    ((norm_nonneg ((f - f) ⟨0, le_rfl⟩)).trans (le_ciSup (f - f).bddAbove_norm ⟨0, le_rfl⟩))
  dist_comm f₁ f₂ := congr_arg iSup (funext fun t ↦ by simp [norm_sub_rev])
  dist_triangle f₁ f₂ f₃ := ciSup_le fun t ↦ calc
    ‖(f₁ - f₃) t‖ = ‖(f₁ - f₂) t + (f₂ - f₃) t‖ := by simp [sub_add_sub_cancel]
    _ ≤ ‖(f₁ - f₂) t‖ + ‖(f₂ - f₃) t‖ := norm_add_le _ _
    _ ≤ (⨆ s, ‖(f₁ - f₂) s‖) + (⨆ s, ‖(f₂ - f₃) s‖) :=
        add_le_add (le_ciSup (f₁ - f₂).bddAbove_norm t) (le_ciSup (f₂ - f₃).bddAbove_norm t)
  eq_of_dist_eq_zero {f₁ f₂} hdist := by
    ext t
    rw [← sub_eq_zero, ← norm_le_zero_iff, ← sub_apply]
    exact (le_ciSup (f₁ - f₂).bddAbove_norm t).trans hdist.le
  dist_eq f₁ f₂ := congr_arg iSup (funext fun t ↦ by
    rw [sub_apply, norm_sub_rev, ← sub_apply, sub_eq_add_neg, add_comm])

theorem norm_def (f : BoundedZAAA E) : ‖f‖ = ⨆ t : Set.Ici (0 : ℝ), ‖f t‖ := by rfl
theorem norm_coe_le_norm (f : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) : ‖f t‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_norm t
theorem norm_le {f : BoundedZAAA E} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ t : Set.Ici (0 : ℝ), ‖f t‖ ≤ C :=
  ⟨fun hC t ↦ (f.norm_coe_le_norm t).trans hC, fun hC ↦ ciSup_le hC⟩

@[simp] theorem norm_const (c : E) : ‖const c‖ = ‖c‖ :=
  le_antisymm (norm_le.mpr fun _ ↦ le_rfl)
    (by simpa using (const c).norm_coe_le_norm ⟨0, le_rfl⟩)

theorem dist_coe_le_dist (f₁ f₂ : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    dist (f₁ t) (f₂ t) ≤ dist f₁ f₂ := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_apply]
  exact (f₁ - f₂).norm_coe_le_norm t

theorem dist_le {f₁ f₂ : BoundedZAAA E} {C : ℝ} :
    dist f₁ f₂ ≤ C ↔ ∀ t : Set.Ici (0 : ℝ), dist (f₁ t) (f₂ t) ≤ C := by
  rw [dist_eq_norm, norm_le]
  exact forall_congr' fun t ↦ by rw [sub_apply, dist_eq_norm]

end AddGroupAndNorm

section Module

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (BoundedZAAA E) where
  smul c f := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    (f.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst.smul c)
@[simp] theorem smul_apply (c : 𝕜) (f : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    (c • f) t = c • f t := by simp [HSMul.hSMul, SMul.smul, extendConst, max_eq_left t.2]

noncomputable instance instModule : Module 𝕜 (BoundedZAAA E) :=
  Function.Injective.module 𝕜 ⟨⟨(⇑), rfl⟩, fun _ _ ↦ funext (add_apply _ _)⟩
    DFunLike.coe_injective (fun _ _ ↦ funext (smul_apply _ _))

noncomputable instance instNormedSpace : NormedSpace 𝕜 (BoundedZAAA E) where
  norm_smul_le c f := norm_le.mpr fun t ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg c)

end Module

section NonUnitalRing

variable {E : Type*} [NonUnitalNormedRing E]

instance instMul : Mul (BoundedZAAA E) where
  mul f₁ f₂ := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    (f₁.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst.mul
      f₂.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst)
@[simp] theorem mul_apply (f₁ f₂ : BoundedZAAA E) (t : Set.Ici (0 : ℝ)) :
    (f₁ * f₂) t = f₁ t * f₂ t := by simp [HMul.hMul, Mul.mul, extendConst, max_eq_left t.2]

noncomputable instance instNonUnitalRing : NonUnitalRing (BoundedZAAA E) :=
  DFunLike.coe_injective.nonUnitalRing (⇑) rfl (fun _ _ ↦ funext (add_apply _ _))
    (fun _ _ ↦ funext (mul_apply _ _)) (fun _ ↦ funext (neg_apply _))
    (fun _ _ ↦ funext (sub_apply _ _)) (fun _ _ ↦ funext (nsmul_apply _ _))
    (fun _ _ ↦ funext (zsmul_apply _ _))

noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (BoundedZAAA E) where
  __ := instNormedAddCommGroup
  __ := instNonUnitalRing
  norm_mul_le f₁ f₂ := norm_le.mpr fun t ↦ by
    rw [mul_apply]
    exact (norm_mul_le (f₁ t) (f₂ t)).trans
      (mul_le_mul (f₁.norm_coe_le_norm t) (f₂.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

end NonUnitalRing

section UnitalRingAndAlgebra

variable {E : Type*} [NormedRing E]

instance instOne : One (BoundedZAAA E) := ⟨const 1⟩
@[simp] theorem one_apply (t : Set.Ici (0 : ℝ)) : (1 : BoundedZAAA E) t = 1 := rfl

/-- Natural-number powers of a bounded asymptotically `ℤ`-almost automorphic function are bounded
asymptotically `ℤ`-almost automorphic. -/
theorem isBoundedAsymptoticallyZAlmostAutomorphic_pow {f : ℝ → E}
    (hf : IsBoundedAsymptoticallyZAlmostAutomorphic f) :
    ∀ n : ℕ, IsBoundedAsymptoticallyZAlmostAutomorphic (f ^ n)
  | 0 => by simpa using isBoundedAsymptoticallyZAlmostAutomorphic_const (1 : E)
  | n + 1 => by rw [pow_succ]; exact (isBoundedAsymptoticallyZAlmostAutomorphic_pow hf n).mul hf

instance instPow : Pow (BoundedZAAA E) ℕ where
  pow f n := ofIsBoundedAsymptoticallyZAlmostAutomorphic
    (isBoundedAsymptoticallyZAlmostAutomorphic_pow
      f.isBoundedAsymptoticallyZAlmostAutomorphic_extendConst n)
@[simp] theorem pow_apply (f : BoundedZAAA E) (n : ℕ) (t : Set.Ici (0 : ℝ)) :
    (f ^ n) t = f t ^ n := by
  change (f.extendConst ^ n) t.1 = f t ^ n
  rw [Pi.pow_apply, extendConst_of_nonneg f t.2]

instance instNatCast : NatCast (BoundedZAAA E) := ⟨fun n ↦ const (n : E)⟩
@[simp] theorem natCast_apply (n : ℕ) (t : Set.Ici (0 : ℝ)) : (n : BoundedZAAA E) t = n := rfl

instance instIntCast : IntCast (BoundedZAAA E) := ⟨fun n ↦ const (n : E)⟩
@[simp] theorem intCast_apply (n : ℤ) (t : Set.Ici (0 : ℝ)) : (n : BoundedZAAA E) t = n := rfl

noncomputable instance instRing : Ring (BoundedZAAA E) :=
  DFunLike.coe_injective.ring (⇑) rfl rfl (fun _ _ ↦ funext (add_apply _ _))
    (fun _ _ ↦ funext (mul_apply _ _)) (fun _ ↦ funext (neg_apply _))
    (fun _ _ ↦ funext (sub_apply _ _)) (fun _ _ ↦ funext (nsmul_apply _ _))
    (fun _ _ ↦ funext (zsmul_apply _ _)) (fun _ _ ↦ funext (pow_apply _ _))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instNormedRing : NormedRing (BoundedZAAA E) where
  __ := instRing
  __ := instNonUnitalNormedRing

noncomputable instance instNormedCommRing {R : Type*} [NormedCommRing R] :
    NormedCommRing (BoundedZAAA R) where
  mul_comm f₁ f₂ := by ext t; rw [mul_apply, mul_apply, mul_comm]

noncomputable instance instAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 E] :
    Algebra 𝕜 (BoundedZAAA E) where
  algebraMap :=
    { toFun := fun c ↦ const (algebraMap 𝕜 E c)
      map_one' := by ext t; simp
      map_mul' := fun _ _ ↦ by ext t; simp
      map_zero' := by ext t; simp
      map_add' := fun _ _ ↦ by ext t; simp }
  commutes' c f := by ext t; simp [Algebra.commutes]
  smul_def' c f := by ext t; simp [Algebra.smul_def]
@[simp] theorem algebraMap_apply {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 E]
    (c : 𝕜) (t : Set.Ici (0 : ℝ)) :
    algebraMap 𝕜 (BoundedZAAA E) c t = algebraMap 𝕜 E c := rfl

noncomputable instance instNormedAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 E] :
    NormedAlgebra 𝕜 (BoundedZAAA E) where
  norm_smul_le c f := norm_le.mpr fun t ↦ by
    rw [Algebra.smul_def, mul_apply, algebraMap_apply, ← Algebra.smul_def, norm_smul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg c)

end UnitalRingAndAlgebra

section DirectSumAndCompleteness

/-- Direct-sum topological linear isomorphism
`ℤAA(ℝ; E) ⊕ ℤC₀(ℝ⁺; E) ≃L[𝕜] ℤAAA(ℝ⁺; E)` (Theorem `PropiZAA(1)` and `PropiZAA(6)`). -/
noncomputable def zaaaDecompEquiv (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    (boundedZAASubmodule 𝕜 E × VanishingPCZSpace E) ≃L[𝕜] BoundedZAAA E :=
  let lm : (boundedZAASubmodule 𝕜 E × VanishingPCZSpace E) →ₗ[𝕜] BoundedZAAA E :=
    { toFun := fun p ↦
        { toFun := fun t ↦ (p.1 : BoundedPCZ E) t.1 + p.2 t
          decomp' :=
            ⟨(p.1 : BoundedPCZ E), p.2.extendZero,
              isBoundedZAlmostAutomorphic_iff.mpr
                ⟨(mem_boundedZAASubmodule _).mp p.1.2, (p.1 : BoundedPCZ E).isBounded_range⟩,
              p.2.isVanishingPCZ_extendZero,
              fun t ↦ by simp [VanishingPCZSpace.extendZero_of_nonneg _ t.2]⟩ }
      map_add' := fun p q ↦ by
        ext t
        simp only [add_apply, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
          BoundedPCZ.add_apply, VanishingPCZSpace.add_apply]
        change ((p.1 : BoundedPCZ E) t.1 + (q.1 : BoundedPCZ E) t.1) + (p.2 t + q.2 t) =
          ((p.1 : BoundedPCZ E) t.1 + p.2 t) + ((q.1 : BoundedPCZ E) t.1 + q.2 t)
        abel
      map_smul' := fun c p ↦ by
        ext t
        simp only [smul_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
          BoundedPCZ.smul_apply, VanishingPCZSpace.smul_apply, RingHom.id_apply]
        change c • (p.1 : BoundedPCZ E) t.1 + c • p.2 t =
          c • ((p.1 : BoundedPCZ E) t.1 + p.2 t)
        rw [smul_add] }
  let e : (boundedZAASubmodule 𝕜 E × VanishingPCZSpace E) ≃ₗ[𝕜] BoundedZAAA E :=
    LinearEquiv.ofBijective lm ⟨fun p q hpq ↦ by
      have hpt : ∀ t : ℝ, 0 ≤ t →
          ((p.1 : BoundedPCZ E) : ℝ → E) t + p.2.extendZero t =
            ((q.1 : BoundedPCZ E) : ℝ → E) t + q.2.extendZero t := fun t ht ↦ by
        have h0 : (lm p) ⟨t, ht⟩ = (lm q) ⟨t, ht⟩ := DFunLike.congr_fun hpq ⟨t, ht⟩
        change (p.1 : BoundedPCZ E) t + p.2 ⟨t, ht⟩ = (q.1 : BoundedPCZ E) t + q.2 ⟨t, ht⟩ at h0
        simpa [VanishingPCZSpace.extendZero_of_nonneg _ ht] using h0
      obtain ⟨hg, hh⟩ := unique_decomp_of_isAsymptoticallyZAlmostAutomorphic
        ((mem_boundedZAASubmodule _).mp p.1.2) ((mem_boundedZAASubmodule _).mp q.1.2)
        p.2.isVanishingPCZ_extendZero q.2.isVanishingPCZ_extendZero hpt
      ext x
      · exact congrFun hg x
      · simpa [VanishingPCZSpace.extendZero_of_nonneg _ x.2] using hh x.1 x.2,
      fun f ↦ by
        obtain ⟨g, h, hg, hh, hfg⟩ := f.decomp'
        have hcoe : (hg.toBoundedPCZ : ℝ → E) = g := funext hg.toBoundedPCZ_apply
        refine ⟨(⟨hg.toBoundedPCZ,
          (mem_boundedZAASubmodule _).mpr (hcoe.symm ▸ hg.isZAlmostAutomorphic)⟩,
          VanishingPCZSpace.ofIsVanishingPCZ hh), ?_⟩
        ext t
        have h1 : (lm (⟨hg.toBoundedPCZ,
            (mem_boundedZAASubmodule _).mpr (hcoe.symm ▸ hg.isZAlmostAutomorphic)⟩,
            VanishingPCZSpace.ofIsVanishingPCZ hh)) t =
              (hg.toBoundedPCZ : BoundedPCZ E) t.1 +
                (VanishingPCZSpace.ofIsVanishingPCZ hh) t := rfl
        rw [h1, hg.toBoundedPCZ_apply, VanishingPCZSpace.ofIsVanishingPCZ_apply]
        exact (hfg t).symm⟩
  { toLinearEquiv := e
    continuous_toFun := AddMonoidHomClass.continuous_of_bound e.toLinearMap 2 fun p ↦
      norm_le.mpr fun t ↦ by
        calc ‖e p t‖ = ‖(p.1 : BoundedPCZ E) t.1 + p.2 t‖ := rfl
          _ ≤ ‖(p.1 : BoundedPCZ E) t.1‖ + ‖p.2 t‖ := norm_add_le _ _
          _ ≤ ‖(p.1 : BoundedPCZ E)‖ + ‖p.2‖ :=
              add_le_add ((p.1 : BoundedPCZ E).norm_coe_le_norm t.1) (p.2.norm_coe_le_norm t)
          _ ≤ max ‖p.1‖ ‖p.2‖ + max ‖p.1‖ ‖p.2‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max ‖p.1‖ ‖p.2‖ := (two_mul _).symm
    continuous_invFun := AddMonoidHomClass.continuous_of_bound e.symm.toLinearMap 3 fun f ↦ by
      have hsum : ∀ t : ℝ, 0 ≤ t →
          f.extendConst t =
            ((e.symm f).1 : BoundedPCZ E) t + (e.symm f).2.extendZero t := fun t ht ↦ by
        have h : ((e.symm f).1 : BoundedPCZ E) t + (e.symm f).2 ⟨t, ht⟩ = f ⟨t, ht⟩ :=
          DFunLike.congr_fun (e.apply_symm_apply f) ⟨t, ht⟩
        rw [extendConst_of_nonneg f ht, VanishingPCZSpace.extendZero_of_nonneg _ ht, h]
      have hbounds := iSup_norm_decomposition_bounds_zaaa
        (isBoundedZAlmostAutomorphic_iff.mpr
          ⟨(mem_boundedZAASubmodule _).mp (e.symm f).1.2,
            ((e.symm f).1 : BoundedPCZ E).isBounded_range⟩)
        (e.symm f).2.isVanishingPCZ_extendZero hsum
      have hfeq : (⨆ t : Set.Ici (0 : ℝ), ‖f.extendConst t.1‖) = ‖f‖ :=
        congr_arg iSup (funext fun t ↦ by simp [extendConst_of_nonneg f t.2])
      have h1 : ‖(e.symm f).1‖ ≤ 3 * ‖f‖ := by
        change (⨆ t : ℝ, ‖((e.symm f).1 : BoundedPCZ E) t‖) ≤ 3 * ‖f‖
        linarith [hbounds.1, hfeq, norm_nonneg f]
      have h2 : ‖(e.symm f).2‖ ≤ 3 * ‖f‖ := by
        have hheq : (⨆ t : Set.Ici (0 : ℝ), ‖(e.symm f).2.extendZero t.1‖) = ‖(e.symm f).2‖ :=
          congr_arg iSup (funext fun t ↦ by simp [VanishingPCZSpace.extendZero_of_nonneg _ t.2])
        linarith [hbounds.2.1, hfeq, hheq, norm_nonneg f]
      exact max_le h1 h2 }

@[simp] theorem zaaaDecompEquiv_apply {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : boundedZAASubmodule 𝕜 E × VanishingPCZSpace E) (t : Set.Ici (0 : ℝ)) :
    zaaaDecompEquiv 𝕜 E p t = (p.1 : BoundedPCZ E) t.1 + p.2 t := by
  dsimp [zaaaDecompEquiv]; rfl

/-- Completeness of `BoundedZAAA E` under the supremum norm when `E` is a Banach space (Theorem
`PropiZAA(6)`). -/
instance instCompleteSpace {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (BoundedZAAA E) :=
  Metric.complete_of_cauchySeq_tendsto fun (u : ℕ → BoundedZAAA E) (hu : CauchySeq u) ↦ by
    choose g h hg hh hdecomp using fun n ↦ (u n).decomp'
    let G : ℕ → BoundedPCZ E := fun n ↦ (hg n).toBoundedPCZ
    let H : ℕ → VanishingPCZSpace E := fun n ↦ VanishingPCZSpace.ofIsVanishingPCZ (hh n)
    have hdiff_bounds : ∀ m n : ℕ, ‖G m - G n‖ ≤ ‖u m - u n‖ ∧ ‖H m - H n‖ ≤ 2 * ‖u m - u n‖ :=
      fun m n ↦ by
        have hb := iSup_norm_decomposition_bounds_zaaa
          (f := (u m - u n).extendConst) (g := g m - g n) (h := h m - h n)
          ((hg m).sub (hg n)) ((hh m).sub (hh n)) fun t ht ↦ by
            simp only [extendConst_of_nonneg _ ht, sub_apply, Pi.sub_apply]
            change (u m).toFun ⟨t, ht⟩ - (u n).toFun ⟨t, ht⟩ =
              (g m t - g n t) + (h m t - h n t)
            rw [hdecomp m ⟨t, ht⟩, hdecomp n ⟨t, ht⟩]
            abel
        have hfeq : (⨆ t : Set.Ici (0 : ℝ), ‖(u m - u n).extendConst t.1‖) = ‖u m - u n‖ :=
          congr_arg iSup (funext fun t ↦ by simp [extendConst_of_nonneg _ t.2])
        have hG_eq : (⨆ t : ℝ, ‖(G m - G n) t‖) = ⨆ t : ℝ, ‖(g m - g n) t‖ :=
          congr_arg iSup (funext fun t ↦ by
            simp only [G, BoundedPCZ.sub_apply, IsBoundedZAlmostAutomorphic.toBoundedPCZ_apply,
              Pi.sub_apply])
        refine ⟨?_, ?_⟩
        · rw [BoundedPCZ.norm_def, hG_eq, ← hfeq]
          exact hb.1
        · rw [VanishingPCZSpace.norm_def, ← hfeq]
          exact hb.2.1
    obtain ⟨G₀, hG₀⟩ := cauchySeq_tendsto_of_complete (u := G) (Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ by
        rw [dist_eq_norm]
        exact (hdiff_bounds m n).1.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩)
    obtain ⟨H₀, hH₀⟩ := cauchySeq_tendsto_of_complete (u := H) (Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
      ⟨N, fun m hm n hn ↦ by
        have h2 := (hdiff_bounds m n).2
        rw [← dist_eq_norm, ← dist_eq_norm] at h2
        linarith [hN m hm n hn]⟩)
    have hG₀_zaa : IsBoundedZAlmostAutomorphic (G₀ : ℝ → E) :=
      isBoundedZAlmostAutomorphic_iff.mpr
        ⟨boundedZAA_isClosed.mem_of_tendsto hG₀
          (Filter.Eventually.of_forall fun n ↦ by
            have hcoe : ((hg n).toBoundedPCZ : ℝ → E) = g n := funext (hg n).toBoundedPCZ_apply
            change IsZAlmostAutomorphic ((hg n).toBoundedPCZ : ℝ → E)
            rw [hcoe]; exact (hg n).isZAlmostAutomorphic),
         G₀.isBounded_range⟩
    let f₀ : BoundedZAAA E :=
      { toFun := fun t ↦ G₀ t.1 + H₀ t
        decomp' := ⟨(G₀ : ℝ → E), H₀.extendZero, hG₀_zaa, H₀.isVanishingPCZ_extendZero,
          fun t ↦ by simp [VanishingPCZSpace.extendZero_of_nonneg _ t.2]⟩ }
    have hnorm_le : ∀ n : ℕ, ‖u n - f₀‖ ≤ ‖G n - G₀‖ + ‖H n - H₀‖ := fun n ↦
      norm_le.mpr fun t ↦ by
        have hf0 : f₀ t = G₀ t.1 + H₀ t := rfl
        have heq : (u n - f₀) t = (G n - G₀) t.1 + (H n - H₀) t := by
          rw [sub_apply, hf0]
          change (u n).toFun t - (G₀ t.1 + H₀ t) = (G n - G₀) t.1 + (H n - H₀) t
          rw [hdecomp n t, BoundedPCZ.sub_apply,
            IsBoundedZAlmostAutomorphic.toBoundedPCZ_apply, VanishingPCZSpace.sub_apply,
            VanishingPCZSpace.ofIsVanishingPCZ_apply]
          abel
        rw [heq]
        exact (norm_add_le _ _).trans
          (add_le_add ((G n - G₀).norm_coe_le_norm t.1) ((H n - H₀).norm_coe_le_norm t))
    have hlim : Tendsto (fun n ↦ ‖G n - G₀‖ + ‖H n - H₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hG₀).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hH₀)
    exact ⟨f₀, tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim)⟩

end DirectSumAndCompleteness
end BoundedZAAA

/-- Completeness of `BoundedZAAA E` under the supremum norm when `E` is complete (Theorem
`PropiZAA(6)`). -/
theorem completeSpace_boundedZAAA {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (BoundedZAAA E) := inferInstance

end BanachSpaces
end Papers.arxiv_2406_08088
