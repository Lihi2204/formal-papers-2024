module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.RationalTermination
public import Papers.arxiv_2404_00078.GeneralTermination

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `Q`-Magnified Interval Exchanges and Rational Shift Grids for Theorem 5

This module provides the scaling and rational-grid machinery underlying the Theorem 5 induced
interval exchange construction (`paper-ids-bcy.tex:3082–3093`):

- **`magnifyIET`**: scales every subinterval length of an interval exchange `T` by `Q ≥ 1` while
  keeping the permutation, conjugating `T` to `T_Q` via `x ↦ Q * x` and preserving the shifted
  fractional-part dynamics.
- **`IsRationalShiftGrid` and `finiteSkyscraper`**: tracks frontier points through
  `origamiEdgeMap`, `origamiEdgeInv`, `returnLevelSet`, `inducedAB`, `extStepSet`, and the
  finite-step skyscraper so every shifted magnified breakpoint lies in `critPts (Q * α) ℓ₀`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section MagnifiedIET

/-- The `Q`-magnification of an interval exchange transformation `T`, scaling every subinterval
length by `Q ≥ 1` while keeping the same permutation. -/
def magnifyIET {d : ℕ} (Q : ℕ) (hQ1 : 1 ≤ Q) (T : Dynamics.IntervalExchange d) :
    Dynamics.IntervalExchange d where
  one_le := T.one_le
  length i := (Q : ℝ) * T.length i
  length_pos i := mul_pos (by exact_mod_cast hQ1) (T.length_pos i)
  perm := T.perm

lemma magnifyIET_length {d : ℕ} (Q : ℕ) (hQ1 : 1 ≤ Q) (T : Dynamics.IntervalExchange d)
    (i : Fin d) :
    (magnifyIET Q hQ1 T).length i = (Q : ℝ) * T.length i := by rfl

lemma magnifyIET_totalLength {d : ℕ} (Q : ℕ) (hQ1 : 1 ≤ Q) (T : Dynamics.IntervalExchange d) :
    (magnifyIET Q hQ1 T).totalLength = (Q : ℝ) * T.totalLength := by
  rw [Dynamics.IntervalExchange.totalLength_def, Dynamics.IntervalExchange.totalLength_def,
    Finset.mul_sum]; rfl

lemma magnifyIET_partEndpoint {d : ℕ} (Q : ℕ) (hQ1 : 1 ≤ Q) (T : Dynamics.IntervalExchange d)
    (i : Fin (d + 1)) :
    (magnifyIET Q hQ1 T).partEndpoint i = (Q : ℝ) * T.partEndpoint i := by
  rw [Dynamics.IntervalExchange.partEndpoint_def, Dynamics.IntervalExchange.partEndpoint_def,
    Finset.mul_sum]; rfl

lemma magnifyIET_translation {d : ℕ} (Q : ℕ) (hQ1 : 1 ≤ Q) (T : Dynamics.IntervalExchange d)
    (i : Fin d) :
    (magnifyIET Q hQ1 T).translation i = (Q : ℝ) * T.translation i := by
  rw [Dynamics.IntervalExchange.translation_def, Dynamics.IntervalExchange.translation_def,
    mul_sub, Finset.mul_sum, Finset.mul_sum]; rfl

lemma magnifyIET_apply_mul {d : ℕ} (Q : ℕ) (hQ1 : 1 ≤ Q) (T : Dynamics.IntervalExchange d)
    {x : ℝ} (hx : x ∈ T.domain) :
    (magnifyIET Q hQ1 T) ((Q : ℝ) * x) = (Q : ℝ) * T x := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
  have hQxi : (Q : ℝ) * x ∈ (magnifyIET Q hQ1 T).subinterval i := by
    rw [Dynamics.IntervalExchange.mem_subinterval_iff, magnifyIET_partEndpoint,
      magnifyIET_partEndpoint]
    exact ⟨mul_le_mul_of_nonneg_left hxi.1 hQpos.le, mul_lt_mul_of_pos_left hxi.2 hQpos⟩
  rw [(magnifyIET Q hQ1 T).apply_of_mem_subinterval hQxi, T.apply_of_mem_subinterval hxi,
    magnifyIET_translation]; ring

lemma magnifyIET_fract_shift {d : ℕ} (Q : ℕ) (hQ1 : 1 ≤ Q) (T : Dynamics.IntervalExchange d)
    {α : ℝ} (hshift : ∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α))
    {u : ℝ} (hu : u ∈ (magnifyIET Q hQ1 T).domain) :
    Int.fract ((magnifyIET Q hQ1 T) u) = Int.fract (u + (Q : ℝ) * α) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  let x := u / (Q : ℝ)
  have hx : x ∈ T.domain := by
    rw [Dynamics.IntervalExchange.mem_domain_iff] at hu ⊢; rw [magnifyIET_totalLength] at hu
    exact ⟨div_nonneg hu.1 hQpos.le, (div_lt_iff₀ hQpos).mpr (by linarith [hu.2])⟩
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp (hshift x hx)
  rw [show (magnifyIET Q hQ1 T) u = u + (Q : ℝ) * α + (((Q : ℤ) * z : ℤ) : ℝ) by
    rw [← mul_div_cancel₀ u hQpos.ne', magnifyIET_apply_mul Q hQ1 T hx,
      show T x = x + α + (z : ℝ) by linarith]; push_cast; ring, Int.fract_add_intCast]

end MagnifiedIET

section RationalShiftGrid

/-- A set `E ⊆ ℝ` lies on the `(Q, α, L, R)` rational shift grid if every frontier point of `E` is
either `1` or of the form `Int.fract (r / Q + m * α)` with `-L ≤ m ≤ R` and `r : ℤ`. -/
def IsRationalShiftGrid (Q : ℕ) (α : ℝ) (L R : ℕ) (E : Set ℝ) : Prop :=
  ∀ z ∈ frontier E, z = 1 ∨
    ∃ m : ℤ, -(L : ℤ) ≤ m ∧ m ≤ (R : ℤ) ∧
      ∃ r : ℤ, z = Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α)

lemma isRationalShiftGrid_def (Q : ℕ) (α : ℝ) (L R : ℕ) (E : Set ℝ) :
    IsRationalShiftGrid Q α L R E ↔
      ∀ z ∈ frontier E, z = 1 ∨
        ∃ m : ℤ, -(L : ℤ) ≤ m ∧ m ≤ (R : ℤ) ∧
          ∃ r : ℤ, z = Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α) := Iff.rfl

lemma IsRationalShiftGrid.mono {Q L₁ L₂ R₁ R₂ : ℕ} {α : ℝ} {E : Set ℝ}
    (hL : L₁ ≤ L₂) (hR : R₁ ≤ R₂) (hE : IsRationalShiftGrid Q α L₁ R₁ E) :
    IsRationalShiftGrid Q α L₂ R₂ E := fun z hz ↦
  (hE z hz).elim Or.inl fun ⟨m, hm1, hm2, r, hzr⟩ ↦ Or.inr ⟨m, by omega, by omega, r, hzr⟩

private lemma isRationalShiftGrid_empty (Q L R : ℕ) (α : ℝ) :
    IsRationalShiftGrid Q α L R ∅ := fun _ hz ↦ by simp at hz

private lemma isRationalShiftGrid_Ico_grid {Q L R : ℕ} {α a b : ℝ}
    (ha : a = 1 ∨ ∃ m : ℤ, -(L : ℤ) ≤ m ∧ m ≤ (R : ℤ) ∧
      ∃ r : ℤ, a = Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α))
    (hb : b = 1 ∨ ∃ m : ℤ, -(L : ℤ) ≤ m ∧ m ≤ (R : ℤ) ∧
      ∃ r : ℤ, b = Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α)) :
    IsRationalShiftGrid Q α L R (Ico a b) := fun z hz ↦ by
  by_cases hab : a < b
  · rw [frontier_Ico hab] at hz; rcases hz with rfl | rfl; exacts [ha, hb]
  · rw [Ico_eq_empty hab, frontier_empty] at hz; exact hz.elim

private lemma IsRationalShiftGrid.union {Q L R : ℕ} {α : ℝ} {A B : Set ℝ}
    (hA : IsRationalShiftGrid Q α L R A) (hB : IsRationalShiftGrid Q α L R B) :
    IsRationalShiftGrid Q α L R (A ∪ B) := fun z hz ↦
  (frontier_union_subset A B hz).elim (fun h ↦ hA z h.1) (fun h ↦ hB z h.2)

private lemma IsRationalShiftGrid.inter {Q L R : ℕ} {α : ℝ} {A B : Set ℝ}
    (hA : IsRationalShiftGrid Q α L R A) (hB : IsRationalShiftGrid Q α L R B) :
    IsRationalShiftGrid Q α L R (A ∩ B) := fun z hz ↦
  (frontier_inter_subset A B hz).elim (fun h ↦ hA z h.1) (fun h ↦ hB z h.2)

private lemma IsRationalShiftGrid.sdiff {Q L R : ℕ} {α : ℝ} {A B : Set ℝ}
    (hA : IsRationalShiftGrid Q α L R A) (hB : IsRationalShiftGrid Q α L R B) :
    IsRationalShiftGrid Q α L R (A \ B) := fun z hz ↦ by
  rw [Set.sdiff_eq] at hz
  exact (frontier_inter_subset A Bᶜ hz).elim (fun h ↦ hA z h.1)
    (fun h ↦ hB z (frontier_compl B ▸ h.2))

private lemma IsRationalShiftGrid.biUnion_finset {ι : Type*} {Q L R : ℕ} {α : ℝ} (s : Finset ι)
    {f : ι → Set ℝ} (hf : ∀ i ∈ s, IsRationalShiftGrid Q α L R (f i)) :
    IsRationalShiftGrid Q α L R (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRationalShiftGrid_empty Q L R α
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isRationalShiftGrid_barrierSet {Sq : Type*} (P : DissipativeSystem Sq)
    {Q : ℕ} (hQ_bar : ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ)) (α : ℝ) :
    IsRationalShiftGrid Q α 0 0 P.barrierSet := fun z hz ↦ by
  have hz_Icc : z ∈ Icc (0 : ℝ) 1 :=
    (closure_minimal (P.barrierFiniteUnion.subset_Ico.trans Ico_subset_Icc_self) isClosed_Icc) hz.1
  by_cases hz1 : z = 1
  · exact Or.inl hz1
  · obtain ⟨r, hr⟩ := hQ_bar z hz
    exact Or.inr ⟨0, le_rfl, le_rfl, r, by
      rw [Int.cast_zero, zero_mul, add_zero, ← hr,
        Int.fract_eq_self.mpr ⟨hz_Icc.1, lt_of_le_of_ne hz_Icc.2 hz1⟩]⟩

/-- Fractional part absorbs an inner fractional part in a sum. -/
lemma fract_add_fract_eq {a b : ℝ} : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  rw [show Int.fract a + b = a + b + ((-⌊a⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
    Int.fract_add_intCast]

/-- Frontier points of the preimage of `E` under `y ↦ Int.fract (y + t)` restricted to `[0, 1)`. -/
lemma frontier_preimage_fract_add_subset {t : ℝ} (E : Set ℝ) :
    frontier ((fun y ↦ Int.fract (y + t)) ⁻¹' E ∩ Ico 0 1) ⊆
      ({0, 1, 1 - Int.fract t} : Set ℝ) ∪ (fun w ↦ Int.fract (w - t)) '' frontier E := by
  let β := Int.fract t; let γ := 1 - β
  have hβ0 : 0 ≤ β := Int.fract_nonneg t; have hβ1 : β < 1 := Int.fract_lt_one t
  intro z hz
  have hz_Icc : z ∈ Icc (0 : ℝ) 1 :=
    (closure_minimal (inter_subset_right.trans Ico_subset_Icc_self) isClosed_Icc) hz.1
  by_cases hz0 : z = 0; · exact Or.inl (Or.inl hz0)
  by_cases hz1 : z = 1; · exact Or.inl (Or.inr (Or.inl hz1))
  by_cases hzγ : z = γ; · exact Or.inl (Or.inr (Or.inr hzγ))
  have hstep (U : Set ℝ) (δ : ℝ) (hUo : IsOpen U) (hzU : z ∈ U) (hU01 : U ⊆ Ioo 0 1)
      (hfr : ∀ x ∈ U, Int.fract (x + t) = x + δ) :
      z ∈ (fun w ↦ Int.fract (w - t)) '' frontier E := by
    refine ⟨z + δ, ⟨mem_closure_iff.mpr fun V hVo hzV ↦ ?_, fun hint ↦ ?_⟩, ?_⟩
    · obtain ⟨x, ⟨hxU, hxV⟩, hxE, _⟩ := mem_closure_iff.mp hz.1 (U ∩ (· + δ) ⁻¹' V)
        (hUo.inter (hVo.preimage (continuous_id.add continuous_const))) ⟨hzU, hzV⟩
      exact ⟨x + δ, hxV, by rwa [mem_preimage, hfr x hxU] at hxE⟩
    · obtain ⟨V, hVsub, hVo, hzV⟩ := mem_interior.mp hint
      exact hz.2 (mem_interior.mpr ⟨U ∩ (· + δ) ⁻¹' V,
        fun x ⟨hxU, hxV⟩ ↦ ⟨by rw [mem_preimage, hfr x hxU]; exact hVsub hxV,
          Ioo_subset_Ico_self (hU01 hxU)⟩,
        hUo.inter (hVo.preimage (continuous_id.add continuous_const)), ⟨hzU, hzV⟩⟩)
    · dsimp only; rw [← hfr z hzU, sub_eq_add_neg, fract_add_fract_eq, add_neg_cancel_right]
      exact Int.fract_eq_self.mpr (Ioo_subset_Ico_self (hU01 hzU))
  rcases lt_or_gt_of_ne hzγ with hlt | hgt
  · refine Or.inr (hstep (Ioo 0 γ) β isOpen_Ioo ⟨lt_of_le_of_ne hz_Icc.1 (Ne.symm hz0), hlt⟩
      (fun _ hx ↦ ⟨hx.1, by dsimp [γ] at hx; linarith [hx.2]⟩) fun x hx ↦ ?_)
    have hfl : ⌊x + t⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith [hx.1, Int.floor_le t],
       by dsimp [γ, β] at hx; linarith [hx.2, Int.floor_add_fract t]⟩
    rw [Int.fract, hfl]; dsimp [β]; linarith [Int.floor_add_fract t]
  · refine Or.inr (hstep (Ioo γ 1) (β - 1) isOpen_Ioo ⟨hgt, lt_of_le_of_ne hz_Icc.2 hz1⟩
      (fun _ hx ↦ ⟨by dsimp [γ] at hx; linarith [hx.1], hx.2⟩) fun x hx ↦ ?_)
    have hfl : ⌊x + t⌋ = ⌊t⌋ + 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; dsimp [γ, β] at hx; linarith [hx.1, Int.floor_add_fract t],
       by push_cast; linarith [hx.2, Int.floor_add_fract t]⟩
    rw [Int.fract, hfl]; push_cast; dsimp [β]; linarith [Int.floor_add_fract t]

/-- Preimage of a rational shift grid under `y ↦ Int.fract (y + a * α)` restricted to `[0, 1)`. -/
lemma isRationalShiftGrid_preimage_fract_add {Q L R L' R' : ℕ} {α : ℝ} (hα : Irrational α)
    (a : ℤ) (hLa : -(L' : ℤ) ≤ -a) (hRa : -a ≤ (R' : ℤ))
    (hL : -(L' : ℤ) ≤ -(L : ℤ) - a) (hR : (R : ℤ) - a ≤ (R' : ℤ))
    {E : Set ℝ} (hE : IsRationalShiftGrid Q α L R E) :
    IsRationalShiftGrid Q α L' R' ((fun y ↦ Int.fract (y + (a : ℝ) * α)) ⁻¹' E ∩ Ico 0 1) := by
  intro z hz
  rcases frontier_preimage_fract_add_subset E hz with (rfl | rfl | rfl) | ⟨w, hw, rfl⟩
  · exact Or.inr ⟨0, by omega, by omega, 0, by simp⟩
  · exact Or.inl rfl
  · by_cases ha0 : a = 0
    · left; simp [ha0]
    · have hpos : 0 < Int.fract ((a : ℝ) * α) := (Int.fract_nonneg _).lt_of_ne' fun h ↦ by
        obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp h
        exact (irrational_iff_ne_rational α).mp hα k a ha0
          (eq_div_of_mul_eq (Int.cast_ne_zero.mpr ha0) (by linarith))
      refine Or.inr ⟨-a, hLa, hRa, 0, ?_⟩
      rw [Int.cast_zero, zero_div, zero_add, Int.cast_neg, neg_mul,
        show -((a : ℝ) * α) = (1 - Int.fract ((a : ℝ) * α)) + ((-⌊(a : ℝ) * α⌋ - 1 : ℤ) : ℝ) by
          push_cast; rw [Int.fract]; ring, Int.fract_add_intCast]
      exact (Int.fract_eq_self.mpr ⟨by linarith [Int.fract_lt_one ((a : ℝ) * α)], by linarith⟩).symm
  · rcases hE w hw with rfl | ⟨m, hm1, hm2, r, rfl⟩
    · refine Or.inr ⟨-a, hLa, hRa, 0, ?_⟩
      dsimp only; rw [Int.cast_zero, zero_div, zero_add, Int.cast_neg, neg_mul,
        show (1 : ℝ) - (a : ℝ) * α = -((a : ℝ) * α) + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast]
    · refine Or.inr ⟨m - a, by omega, by omega, r, ?_⟩
      dsimp only; rw [sub_eq_add_neg, fract_add_fract_eq]; congr 1; push_cast; ring

private lemma isRationalShiftGrid_preimage_split {Sq : Type*} {Q L R L' R' : ℕ} {α : ℝ}
    (hα : Irrational α) (a : ℤ) (hLa : -(L' : ℤ) ≤ -a) (hRa : -a ≤ (R' : ℤ))
    (hL : -(L' : ℤ) ≤ -(L : ℤ) - a) (hR : (R : ℤ) - a ≤ (R' : ℤ))
    {T : Sq × ℝ → Sq × ℝ} {S : Set (Sq × ℝ)}
    (hS : ∀ c : Sq, IsRationalShiftGrid Q α L R (Prod.mk c ⁻¹' S)) (c₀ c_lo c_hi : Sq)
    {s : ℝ} (hs_grid : s = 1 ∨ ∃ m : ℤ, -(L' : ℤ) ≤ m ∧ m ≤ (R' : ℤ) ∧
      ∃ r : ℤ, s = Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α))
    (hlo : ∀ y ∈ Ico 0 s, T (c₀, y) = (c_lo, Int.fract (y + (a : ℝ) * α)))
    (hhi : ∀ y ∈ Ico s 1, T (c₀, y) = (c_hi, Int.fract (y + (a : ℝ) * α))) :
    IsRationalShiftGrid Q α L' R' (Prod.mk c₀ ⁻¹' (T ⁻¹' S ∩ (univ ×ˢ Ico 0 1))) := by
  have h0_grid : (0 : ℝ) = 1 ∨ ∃ m : ℤ, -(L' : ℤ) ≤ m ∧ m ≤ (R' : ℤ) ∧
      ∃ r : ℤ, (0 : ℝ) = Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α) :=
    Or.inr ⟨0, by omega, by omega, 0, by simp⟩
  rw [show Prod.mk c₀ ⁻¹' (T ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) =
      (((fun y ↦ Int.fract (y + (a : ℝ) * α)) ⁻¹' (Prod.mk c_lo ⁻¹' S) ∩ Ico 0 1) ∩ Ico 0 s) ∪
      (((fun y ↦ Int.fract (y + (a : ℝ) * α)) ⁻¹' (Prod.mk c_hi ⁻¹' S) ∩ Ico 0 1) ∩ Ico s 1)
      from by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and, mem_union, mem_Ico]
    refine ⟨fun ⟨hm, hy0, hy1⟩ ↦ ?_, ?_⟩
    · by_cases hys : y < s
      · exact Or.inl ⟨⟨by rwa [hlo y ⟨hy0, hys⟩] at hm, hy0, hy1⟩, hy0, hys⟩
      · exact Or.inr ⟨⟨by rwa [hhi y ⟨not_lt.mp hys, hy1⟩] at hm, hy0, hy1⟩, not_lt.mp hys, hy1⟩
    · rintro (⟨⟨hm, hy0, hy1⟩, _, hys⟩ | ⟨⟨hm, hy0, hy1⟩, hys, _⟩)
      · exact ⟨by rwa [hlo y ⟨hy0, hys⟩], hy0, hy1⟩
      · exact ⟨by rwa [hhi y ⟨hys, hy1⟩], hy0, hy1⟩]
  exact ((isRationalShiftGrid_preimage_fract_add hα a hLa hRa hL hR (hS c_lo)).inter
      (isRationalShiftGrid_Ico_grid h0_grid hs_grid)).union
    ((isRationalShiftGrid_preimage_fract_add hα a hLa hRa hL hR (hS c_hi)).inter
      (isRationalShiftGrid_Ico_grid hs_grid (Or.inl rfl)))

private lemma isRationalShiftGrid_preimage_origamiEdgeMap {Sq : Type*}
    (P : DissipativeSystem Sq) {Q L R : ℕ} {α : ℝ} (hα : Irrational α) :
    ∀ m : ℕ, ∀ {S : Set (Sq × ℝ)},
      (∀ c : Sq, IsRationalShiftGrid Q α L R (Prod.mk c ⁻¹' S)) →
      ∀ c : Sq, IsRationalShiftGrid Q α (L + m) R
        (Prod.mk c ⁻¹' ((origamiEdgeMap P.origami α)^[m] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)))
  | 0, S, hS, c => by
    rw [show Prod.mk c ⁻¹' ((origamiEdgeMap P.origami α)^[0] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) =
        (Prod.mk c ⁻¹' S) ∩ Ico 0 1 from by ext y; simp]
    exact (hS c).inter (isRationalShiftGrid_Ico_grid
      (Or.inr ⟨0, by omega, by omega, 0, by simp⟩) (Or.inl rfl))
  | m + 1, S, hS, c => by
    have hβ0 : 0 < Int.fract α := (Int.fract_nonneg α).lt_of_ne' fun h ↦ by
      obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp h; exact hα.ne_int k hk.symm
    let γ : ℝ := 1 - Int.fract α
    rw [show (origamiEdgeMap P.origami α)^[m + 1] ⁻¹' S ∩ (univ ×ˢ Ico 0 1) =
        origamiEdgeMap P.origami α ⁻¹'
          ((origamiEdgeMap P.origami α)^[m] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) ∩ (univ ×ˢ Ico 0 1) from by
        ext p; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and,
          Function.iterate_succ_apply]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, origamiEdgeMap_snd_mem_Ico P.origami α p⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩, show L + (m + 1) = (L + m) + 1 by omega]
    refine isRationalShiftGrid_preimage_split hα 1 (by omega) (by omega) (by omega) (by omega)
      (isRationalShiftGrid_preimage_origamiEdgeMap P hα m hS) c
      (P.origami.σa ((P.origami.σb ^ ⌊α⌋.toNat) c))
      (P.origami.σa ((P.origami.σb ^ (⌊α⌋ + 1).toNat) c)) (s := γ)
      (Or.inr ⟨-1, by omega, by omega, 0, by
        rw [Int.cast_zero, zero_div, zero_add,
          show ((-1 : ℤ) : ℝ) * α = γ + ((-⌊α⌋ - 1 : ℤ) : ℝ) by
            dsimp [γ]; push_cast; rw [Int.fract]; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨by linarith [Int.fract_lt_one α], by linarith⟩]⟩)
      (fun y ⟨h1, h2⟩ ↦ by
        have hfl : ⌊y + α⌋ = ⌊α⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith [Int.floor_le α], by dsimp [γ] at h2; linarith [Int.floor_add_fract α]⟩
        simp [origamiEdgeMap_def, hfl])
      (fun y ⟨h1, h2⟩ ↦ by
        have hfl : ⌊y + α⌋ = ⌊α⌋ + 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; dsimp [γ] at h1; linarith [Int.floor_add_fract α],
           by push_cast; linarith [Int.floor_add_fract α, Int.fract_lt_one α]⟩
        simp [origamiEdgeMap_def, hfl])

private lemma isRationalShiftGrid_preimage_origamiEdgeInv {Sq : Type*}
    (P : DissipativeSystem Sq) {Q L R : ℕ} {α : ℝ} (hα : Irrational α) :
    ∀ m : ℕ, ∀ {S : Set (Sq × ℝ)},
      (∀ c : Sq, IsRationalShiftGrid Q α L R (Prod.mk c ⁻¹' S)) →
      ∀ c : Sq, IsRationalShiftGrid Q α L (R + m)
        (Prod.mk c ⁻¹' ((origamiEdgeInv P.origami α)^[m] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)))
  | 0, S, hS, c => by
    rw [show Prod.mk c ⁻¹' ((origamiEdgeInv P.origami α)^[0] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) =
        (Prod.mk c ⁻¹' S) ∩ Ico 0 1 from by ext y; simp]
    exact (hS c).inter (isRationalShiftGrid_Ico_grid
      (Or.inr ⟨0, by omega, by omega, 0, by simp⟩) (Or.inl rfl))
  | m + 1, S, hS, c => by
    let β : ℝ := Int.fract α
    rw [show (origamiEdgeInv P.origami α)^[m + 1] ⁻¹' S ∩ (univ ×ˢ Ico 0 1) =
        origamiEdgeInv P.origami α ⁻¹'
          ((origamiEdgeInv P.origami α)^[m] ⁻¹' S ∩ (univ ×ˢ Ico 0 1)) ∩ (univ ×ˢ Ico 0 1) from by
        ext p; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and,
          Function.iterate_succ_apply]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, origamiEdgeInv_snd_mem_Ico P.origami α p⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩, show R + (m + 1) = (R + m) + 1 by omega]
    refine isRationalShiftGrid_preimage_split hα (-1) (by omega) (by omega) (by omega) (by omega)
      (isRationalShiftGrid_preimage_origamiEdgeInv P hα m hS) c
      ((P.origami.σb ^ (-(-⌊α⌋ - 1)).toNat)⁻¹ (P.origami.σa⁻¹ c))
      ((P.origami.σb ^ (-(-⌊α⌋)).toNat)⁻¹ (P.origami.σa⁻¹ c)) (s := β)
      (Or.inr ⟨1, by omega, by omega, 0, by simp [β]⟩)
      (fun y ⟨h1, h2⟩ ↦ by
        have hfl : ⌊y - α⌋ = -⌊α⌋ - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [Int.floor_add_fract α, Int.fract_lt_one α],
           by push_cast; dsimp [β] at h2; linarith [Int.floor_add_fract α]⟩
        rw [origamiEdgeInv_def, hfl]; simp [sub_eq_add_neg])
      (fun y ⟨h1, h2⟩ ↦ by
        have hfl : ⌊y - α⌋ = -⌊α⌋ := Int.floor_eq_iff.mpr
          ⟨by push_cast; dsimp [β] at h1; linarith [Int.floor_add_fract α],
           by push_cast; linarith [Int.floor_add_fract α, Int.fract_nonneg α]⟩
        rw [origamiEdgeInv_def, hfl]; simp [sub_eq_add_neg])

private lemma isRationalShiftGrid_edgeSetAB {Sq : Type*} (P : DissipativeSystem Sq)
    {Q : ℕ} (hQ_bar : ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ)) (α : ℝ)
    (c : Sq) : IsRationalShiftGrid Q α 0 0 (Prod.mk c ⁻¹' edgeSetAB P) := by
  by_cases hc : c = P.jumpTargetSquare ∨ c = P.origami.σa P.barrierSquare
  · rw [show Prod.mk c ⁻¹' edgeSetAB P = P.barrierSet from by ext y; simp [mem_edgeSetAB_iff, hc]]
    exact isRationalShiftGrid_barrierSet P hQ_bar α
  · rw [show Prod.mk c ⁻¹' edgeSetAB P = ∅ from by ext y; simp [mem_edgeSetAB_iff, hc]]
    exact isRationalShiftGrid_empty Q 0 0 α

private lemma isRationalShiftGrid_returnLevelSet {Sq : Type*} (P : DissipativeSystem Sq)
    {Q L R : ℕ} {α : ℝ} (hQ_bar : ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ))
    (T : Sq × ℝ → Sq × ℝ) (n : ℕ)
    (hpre : ∀ m ≤ n, ∀ c : Sq, IsRationalShiftGrid Q α L R
      (Prod.mk c ⁻¹' (T^[m] ⁻¹' edgeSetAB P ∩ (univ ×ˢ Ico 0 1)))) (c : Sq) :
    IsRationalShiftGrid Q α L R (Prod.mk c ⁻¹' returnLevelSet T (edgeSetAB P) n) := by
  cases n with
  | zero =>
    rw [show Prod.mk c ⁻¹' returnLevelSet T (edgeSetAB P) 0 = ∅ from by
      ext y; simp [mem_returnLevelSet_iff]]
    exact isRationalShiftGrid_empty Q L R α
  | succ k =>
    have hpiece (m : ℕ) (hm : m ≤ k + 1) :
        IsRationalShiftGrid Q α L R (Prod.mk c ⁻¹' (edgeSetAB P ∩ T^[m] ⁻¹' edgeSetAB P)) := by
      rw [show Prod.mk c ⁻¹' (edgeSetAB P ∩ T^[m] ⁻¹' edgeSetAB P) =
          (Prod.mk c ⁻¹' edgeSetAB P) ∩
            (Prod.mk c ⁻¹' (T^[m] ⁻¹' edgeSetAB P ∩ (univ ×ˢ Ico 0 1))) from by
        ext y; simp only [mem_preimage, mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, edgeSetAB_subset_Ico P h1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩]
      exact ((isRationalShiftGrid_edgeSetAB P hQ_bar α c).mono (Nat.zero_le L)
        (Nat.zero_le R)).inter (hpre m hm c)
    rw [show Prod.mk c ⁻¹' returnLevelSet T (edgeSetAB P) (k + 1) =
        (Prod.mk c ⁻¹' (edgeSetAB P ∩ T^[k + 1] ⁻¹' edgeSetAB P)) \
          ⋃ m ∈ Finset.Ico 1 (k + 1), Prod.mk c ⁻¹' (edgeSetAB P ∩ T^[m] ⁻¹' edgeSetAB P) from by
      ext y; simp only [mem_preimage, mem_returnLevelSet_iff, Set.mem_sdiff, mem_inter_iff,
        mem_iUnion, Finset.mem_Ico, not_exists, not_and]
      exact ⟨fun ⟨_, h1, h2, hno⟩ ↦ ⟨⟨h1, h2⟩, fun m hm _ ↦ hno m hm.1 hm.2⟩,
        fun ⟨⟨h1, h2⟩, hno⟩ ↦
          ⟨Nat.succ_pos k, h1, h2, fun m hm1 hmk hm ↦ hno m ⟨hm1, hmk⟩ h1 hm⟩⟩]
    exact (hpiece (k + 1) le_rfl).sdiff
      (IsRationalShiftGrid.biUnion_finset (Finset.Ico 1 (k + 1)) fun m hm ↦
        hpiece m (Finset.mem_Ico.mp hm).2.le)

private lemma isRationalShiftGrid_extStepSet {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {Q : ℕ} (hQ_bar : ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ))
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∀ s : ℕ, ∃ M : ℕ, IsRationalShiftGrid Q α 0 M (extStepSet P α s) := by
  intro s; induction s with
  | zero => exact ⟨0, by rw [extStepSet_zero]; exact isRationalShiftGrid_barrierSet P hQ_bar α⟩
  | succ s ih =>
    obtain ⟨M, ih⟩ := ih
    have hE : ({P.jumpTargetSquare} ×ˢ extStepSet P α s : Set (Sq × ℝ)) ⊆ edgeSetAB P :=
      fun ⟨_, _⟩ ⟨hc, hy⟩ ↦ edgeSetA_subset_edgeSetAB P
        (mem_edgeSetA_iff.mpr ⟨hc, extStepSet_subset_barrierSet P α s hy⟩)
    obtain ⟨N₀, _, him_eq⟩ := image_inducedAB_eq_biUnion P hα0 hα hne hE
    have hE_grid (c : Sq) : IsRationalShiftGrid Q α 0 M
        (Prod.mk c ⁻¹' ({P.jumpTargetSquare} ×ˢ extStepSet P α s)) := by
      by_cases hc : c = P.jumpTargetSquare
      · rw [show Prod.mk c ⁻¹' ({P.jumpTargetSquare} ×ˢ extStepSet P α s) = extStepSet P α s
          from by ext y; simp [hc]]; exact ih
      · rw [show Prod.mk c ⁻¹' ({P.jumpTargetSquare} ×ˢ extStepSet P α s) = ∅ from by
          ext y; simp [hc]]; exact isRationalShiftGrid_empty Q 0 M α
    have him_grid (c : Sq) : IsRationalShiftGrid Q α 0 (M + N₀)
        (Prod.mk c ⁻¹' ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s))) := by
      rw [him_eq, preimage_iUnion₂]
      refine IsRationalShiftGrid.biUnion_finset (Finset.Icc 1 N₀) fun n hn ↦ ?_
      have hnN₀ := (Finset.mem_Icc.mp hn).2
      exact (isRationalShiftGrid_returnLevelSet P hQ_bar (origamiEdgeInv P.origami α) n
        (fun m hm c' ↦ (isRationalShiftGrid_preimage_origamiEdgeInv P hα m
          (isRationalShiftGrid_edgeSetAB P hQ_bar α) c').mono le_rfl (by omega)) c).inter
        ((isRationalShiftGrid_preimage_origamiEdgeInv P hα n hE_grid c).mono le_rfl (by omega))
    refine ⟨M + N₀, ?_⟩
    rw [show extStepSet P α (s + 1) = extStepSet P α s ∩
        ((Prod.mk P.jumpTargetSquare ⁻¹'
            ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s))) ∪
         (Prod.mk (P.origami.σa P.barrierSquare) ⁻¹'
            ((inducedAB P α) '' ({P.jumpTargetSquare} ×ˢ extStepSet P α s)))) from by
      ext y; simp [mem_extStepSet_succ_iff]]
    exact (ih.mono le_rfl (Nat.le_add_right M N₀)).inter
      ((him_grid P.jumpTargetSquare).union (him_grid (P.origami.σa P.barrierSquare)))

/-- Finite-step skyscraper built from `extStepSet P α N` up to return bound `N₀`. -/
noncomputable def finiteSkyscraper {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (N N₀ : ℕ) :
    Set (Sq × ℝ) :=
  ⋃ n ∈ Finset.Icc 1 N₀, ⋃ k ∈ Finset.range n, (origamiEdgeMap P.origami α)^[k] ''
    (({P.jumpTargetSquare} ×ˢ extStepSet P α N) ∩
      returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) n)

lemma finiteSkyscraper_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (N N₀ : ℕ) :
    finiteSkyscraper P α N N₀ =
      ⋃ n ∈ Finset.Icc 1 N₀, ⋃ k ∈ Finset.range n, (origamiEdgeMap P.origami α)^[k] ''
        (({P.jumpTargetSquare} ×ˢ extStepSet P α N) ∩
          returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) n) := by rfl

/-- Fiberwise finite-interval-union and rational-shift-grid structure of `finiteSkyscraper`. -/
lemma finiteSkyscraper_fibers_and_grid {Sq : Type*} [Finite Sq] (P : DissipativeSystem Sq)
    {Q : ℕ} (hQ_bar : ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ))
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) (N : ℕ) :
    ∃ (N₀ M : ℕ), 1 ≤ N₀ ∧
      (∀ q : Sq × ℝ, q.2 ∈ Ico 0 1 →
        1 ≤ firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ∧
        firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ≤ N₀) ∧
      HasFiniteIntervalUnionFibers P (finiteSkyscraper P α N N₀) ∧
      ∀ c : Sq, IsRationalShiftGrid Q α N₀ M (Prod.mk c ⁻¹' finiteSkyscraper P α N N₀) := by
  obtain ⟨N₀, hN₀, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  obtain ⟨M₀, hext_g⟩ := isRationalShiftGrid_extStepSet P hQ_bar hα0 hα hne N
  have hpiece_eq (n k : ℕ) :
      (origamiEdgeMap P.origami α)^[k] ''
        (({P.jumpTargetSquare} ×ˢ extStepSet P α N) ∩
          returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) n) =
      (origamiEdgeInv P.origami α)^[k] ⁻¹'
        (({P.jumpTargetSquare} ×ˢ extStepSet P α N) ∩
          returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) n) ∩ (univ ×ˢ Ico 0 1) :=
    image_origamiEdgeMap_iterate_eq P α k
      (inter_subset_right.trans ((returnLevelSet_subset n).trans (edgeSetAB_subset_Ico P)))
  refine ⟨N₀, M₀ + N₀, hN₀, fun q hq ↦ ⟨(hfwd q hq).1, (hfwd q hq).2.1⟩, ?_, fun c ↦ ?_⟩
  · rw [finiteSkyscraper_def]
    refine HasFiniteIntervalUnionFibers.biUnion_finset (Finset.Icc 1 N₀) fun n _ ↦
      HasFiniteIntervalUnionFibers.biUnion_finset (Finset.range n) fun k _ ↦ ?_
    rw [hpiece_eq n k]
    exact ((HasFiniteIntervalUnionFibers.singleton_prod P.jumpTargetSquare
      (extStepSet_isFiniteIntervalUnion P hα0 hα hne N)).inter
        (hasFiniteIntervalUnionFibers_returnLevelSet_map P α n)).preimage_origamiEdgeInv α k
  · rw [finiteSkyscraper_def, preimage_iUnion₂]
    refine IsRationalShiftGrid.biUnion_finset (Finset.Icc 1 N₀) fun n hn ↦ ?_
    rw [preimage_iUnion₂]
    refine IsRationalShiftGrid.biUnion_finset (Finset.range n) fun k hk ↦ ?_
    rw [hpiece_eq n k]
    have hnN₀ := (Finset.mem_Icc.mp hn).2; have hkN₀ := (Finset.mem_range.mp hk).le.trans hnN₀
    have hbase (c' : Sq) : IsRationalShiftGrid Q α N₀ M₀
        (Prod.mk c' ⁻¹' (({P.jumpTargetSquare} ×ˢ extStepSet P α N) ∩
          returnLevelSet (origamiEdgeMap P.origami α) (edgeSetAB P) n)) := by
      have h1 : IsRationalShiftGrid Q α N₀ M₀
          (Prod.mk c' ⁻¹' ({P.jumpTargetSquare} ×ˢ extStepSet P α N)) := by
        by_cases hc' : c' = P.jumpTargetSquare
        · rw [show Prod.mk c' ⁻¹' ({P.jumpTargetSquare} ×ˢ extStepSet P α N) = extStepSet P α N
            from by ext y; simp [hc']]; exact hext_g.mono (Nat.zero_le N₀) le_rfl
        · rw [show Prod.mk c' ⁻¹' ({P.jumpTargetSquare} ×ˢ extStepSet P α N) = ∅ from by
            ext y; simp [hc']]; exact isRationalShiftGrid_empty Q N₀ M₀ α
      exact h1.inter (isRationalShiftGrid_returnLevelSet P hQ_bar (origamiEdgeMap P.origami α) n
        (fun m hm c'' ↦ (isRationalShiftGrid_preimage_origamiEdgeMap P hα m
          (isRationalShiftGrid_edgeSetAB P hQ_bar α) c'').mono (by omega) (Nat.zero_le _)) c')
    exact (isRationalShiftGrid_preimage_origamiEdgeInv P hα k hbase c).mono le_rfl (by omega)

/-- When `extStepSet P α N` stabilizes a.e., `finiteSkyscraper P α N N₀` agrees a.e. with
`infSkyscraper P α`. -/
lemma finiteSkyscraper_ae_eq_infSkyscraper {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {N N₀ : ℕ}
    (hstab : extStepSet P α N =ᵐ[volume] extStepSet P α (N + 1))
    (hret_bd : ∀ q : Sq × ℝ, q.2 ∈ Ico 0 1 →
      1 ≤ firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ∧
      firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q ≤ N₀) :
    finiteSkyscraper P α N N₀ =ᵐ[Measure.count.prod volume] infSkyscraper P α := by
  have hinf_eq := (extInfSet_ae_eq_of_step_ae_eq P hα0 hα hne N hstab).2
  have hsub_inf : infSkyscraper P α ⊆ finiteSkyscraper P α N N₀ := fun r hr ↦ by
    rw [infSkyscraper_def, mem_iUnion] at hr; obtain ⟨⟨m, ⟨k, hk⟩⟩, q, ⟨hq, hret⟩, rfl⟩ := hr
    have hm1 : m + 1 ≤ N₀ := by
      rw [← firstReturnTime_eq_of_mem_returnLevelSet hret]
      exact (hret_bd q (edgeSetAB_subset_Ico P (returnLevelSet_subset (m + 1) hret)).2).2
    rw [finiteSkyscraper_def, mem_iUnion₂]
    refine ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hm1⟩, ?_⟩
    rw [mem_iUnion₂]; refine ⟨k, Finset.mem_range.mpr hk, q, ⟨?_, hret⟩, rfl⟩
    rw [infEdgeA_def] at hq; exact ⟨hq.1, extInfSet_subset_extStepSet P α N hq.2⟩
  refine measure_symmDiff_eq_zero_iff.mp ?_
  rw [show symmDiff (finiteSkyscraper P α N N₀) (infSkyscraper P α) =
      finiteSkyscraper P α N N₀ \ infSkyscraper P α from by
    ext r; simp only [mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim id fun h2 ↦ (h2.2 (hsub_inf h2.1)).elim, Or.inl⟩]
  refine measure_mono_null (t := ⋃ n ∈ Finset.Icc 1 N₀, ⋃ k ∈ Finset.range n,
      (origamiEdgeMap P.origami α)^[k] '' ({P.jumpTargetSquare} ×ˢ
        (extStepSet P α N \ extInfSet P α))) ?_
    ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun n _ ↦
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k _ ↦ ?_)
  · rintro r ⟨hrF, hr_not⟩; rw [finiteSkyscraper_def, mem_iUnion₂] at hrF
    obtain ⟨n, hn, hrF⟩ := hrF; rw [mem_iUnion₂] at hrF
    obtain ⟨k, hk, q, ⟨⟨hqc, hqy⟩, hret⟩, rfl⟩ := hrF
    refine mem_iUnion₂.mpr
      ⟨n, hn, mem_iUnion₂.mpr ⟨k, hk, q, ⟨hqc, hqy, fun hq_inf ↦ hr_not ?_⟩, rfl⟩⟩
    obtain ⟨m, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (n := n) (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)
    rw [infSkyscraper_def, mem_iUnion]
    exact ⟨⟨m, ⟨k, Finset.mem_range.mp hk⟩⟩, q, ⟨by rw [infEdgeA_def]; exact ⟨hqc, hq_inf⟩, hret⟩,
      rfl⟩
  · have hS_sub : ({P.jumpTargetSquare} ×ˢ (extStepSet P α N \ extInfSet P α) : Set (Sq × ℝ)) ⊆
        univ ×ˢ Ico 0 1 := fun ⟨_, _⟩ ⟨_, hy, _⟩ ↦
      ⟨trivial, (extStepSet_isFiniteIntervalUnion P hα0 hα hne N).subset_Ico hy⟩
    let _ : Fintype Sq := Fintype.ofFinite Sq; have : Nonempty Sq := P.isConnected_origami.nonempty
    have hS_m : MeasurableSet ({P.jumpTargetSquare} ×ˢ (extStepSet P α N \ extInfSet P α)) :=
      (measurableSet_singleton _).prod ((extStepSet_isFiniteIntervalUnion P hα0 hα hne
        N).measurableSet.diff (measurableSet_extInfSet P hα0 hα hne))
    have him_m : MeasurableSet ((origamiEdgeMap P.origami α)^[k] ''
        ({P.jumpTargetSquare} ×ˢ (extStepSet P α N \ extInfSet P α))) := by
      rw [image_origamiEdgeMap_iterate_eq P α k hS_sub]
      exact (hS_m.preimage ((measurable_origamiEdgeInv P.origami α).iterate k)).inter
        (MeasurableSet.univ.prod measurableSet_Ico)
    have hmp_orig : MeasurePreserving (origamiEdgeMap P.origami α)
        (Measure.count.prod (volume.restrict (Ico 0 1)))
        (Measure.count.prod (volume.restrict (Ico 0 1))) := by
      rw [show Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)) =
          (Fintype.card Sq : ℝ≥0∞) • origamiEdgeMeasure Sq from by
        rw [origamiEdgeMeasure_def, smul_smul, ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_smul]]
      exact (measurePreserving_origamiEdgeMap P.origami hα0.le).smul_measure _
    rw [count_prod_eq_restrict_Ico him_m (by
          rw [image_origamiEdgeMap_iterate_eq P α k hS_sub]; exact inter_subset_right),
        ← (hmp_orig.iterate k).measure_preimage him_m.nullMeasurableSet,
        measure_congr (show (origamiEdgeMap P.origami α)^[k] ⁻¹'
            ((origamiEdgeMap P.origami α)^[k] ''
              ({P.jumpTargetSquare} ×ˢ (extStepSet P α N \ extInfSet P α))) =ᵐ[
            Measure.count.prod (volume.restrict (Ico 0 1))]
            ({P.jumpTargetSquare} ×ˢ (extStepSet P α N \ extInfSet P α)) from by
          refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null (t := (univ ×ˢ Ico 0 1)ᶜ)
            (fun p hp hpI ↦ ?_) (by
              rw [show (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = univ ×ˢ (Ico (0 : ℝ) 1)ᶜ from by
                  ext ⟨_, _⟩; simp, Measure.prod_prod,
                Measure.restrict_apply measurableSet_Ico.compl,
                compl_inter_self, measure_empty, mul_zero]))
          have hiff : p ∈ (origamiEdgeMap P.origami α)^[k] ⁻¹'
              ((origamiEdgeMap P.origami α)^[k] ''
                ({P.jumpTargetSquare} ×ˢ (extStepSet P α N \ extInfSet P α))) ↔
              p ∈ ({P.jumpTargetSquare} ×ˢ (extStepSet P α N \ extInfSet P α)) :=
            ⟨fun ⟨q, hq, hqp⟩ ↦ by
              have hinv := congrArg ((origamiEdgeInv P.origami α)^[k]) hqp
              rw [origamiEdgeInv_iterate_origamiEdgeMap_iterate _ _ _ (hS_sub hq).2,
                origamiEdgeInv_iterate_origamiEdgeMap_iterate _ _ _ hpI.2] at hinv
              exact hinv ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [h2 (hiff.mp h1), h2 (hiff.mpr h1)]),
        ← count_prod_eq_restrict_Ico hS_m hS_sub, count_prod_singleton_prod P]
    exact measure_mono_null (fun _ h ↦ Or.inr h) (measure_symmDiff_eq_zero_iff.mpr hinf_eq)

end RationalShiftGrid

end Papers.arxiv_2404_00078
