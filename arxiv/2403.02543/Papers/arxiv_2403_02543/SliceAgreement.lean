module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2403_02543.LineError
public import Papers.arxiv_2403_02543.LowDegreeBivariate
public import Papers.arxiv_2403_02543.PlaneGeometry
public import Papers.arxiv_2403_02543.PlaneSelfCorrect

import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-Space Slice Geometry and Agreement Budgets for Friedl–Sudan LDT

This module develops the modular 3-space slice lemmas supporting `LowDegreeTest.lean`:

- `indepCompletions`, `card_indepCompletions`: linearly independent completions `(v₁, v₂)` of a
  nonzero direction `w₀ ∈ F^n`.
- `sum_indepCompletions_horiz_linePointError_le`: uniform `≤ 101 / 10000` average error on every
  horizontal 2-plane `Π_c = (x₀ + c • v₂, w₀, v₁)` (`c ∈ F*`).
- `linePointError_plane_shift0`, `eval_planePoly_shift0`, `sum_indepCompletions_horiz_slice_err_le`:
  translation covariance of `planePoly` along `w₀` and single-column slice error averages.
- `sliceSX`, `sliceSY`, `sliceB3D`, `sliceW`: vertical/horizontal good-plane sets, 3D disagreement
  set, and combined budget `W`, together with `sliceW_avg_le`, `slicePS_extract`, and
  `sliceBcol_avg_le`.

## Main results

* `Papers.arxiv_2403_02543.sliceW_avg_le`: average 3-space budget `E[W] ≤ 215 / 1000`.
* `Papers.arxiv_2403_02543.slicePS_extract`: subset Polishchuk–Spielman extraction on any 3-space
  with `W ≤ 47 / 100`.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset Polynomial
open scoped Polynomial.Bivariate BigOperators

/-! ### Independent Completions of a Line Direction `w₀` -/

/-- Ordered pairs `(v₁, v₂)` completing `w₀ ≠ 0` to a linearly independent triple `(w₀, v₁, v₂)`. -/
@[expose] def indepCompletions (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (w₀ : Fin n → F) : Finset ((Fin n → F) × (Fin n → F)) :=
  Finset.univ.filter fun vw =>
    (∀ c : F, vw.1 ≠ c • w₀) ∧ (∀ c₁ c₂ : F, vw.2 ≠ c₁ • w₀ + c₂ • vw.1)

theorem indepCompletions_subset_indepPairs {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (w₀ : Fin n → F) :
    indepCompletions n F w₀ ⊆ indepPairs n F := by
  intro ⟨v₁, v₂⟩ hmem
  have h := (Finset.mem_filter.mp hmem).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro hv0; exact h.1 0 (by rw [zero_smul]; exact hv0)
  · intro c hc; exact h.2 0 c (by rw [zero_smul, zero_add]; exact hc)

theorem card_indepCompletions {n : ℕ} (hn : 3 ≤ n) {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) :
    (indepCompletions n F w₀).card =
      (Fintype.card F ^ n - Fintype.card F) * (Fintype.card F ^ n - Fintype.card F ^ 2) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqn_ge_q2 : q ^ 2 ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hqn_ge_q : q ≤ q ^ n := (Nat.le_self_pow two_ne_zero q).trans hqn_ge_q2
  let S₁ : Finset (Fin n → F) := Finset.univ.filter fun v₁ => ∀ c : F, v₁ ≠ c • w₀
  have hS₁_card : S₁.card = q ^ n - q := by
    have hline : (Finset.univ.filter fun v₁ : Fin n → F => ∃ c : F, v₁ = c • w₀) =
        Finset.univ.image (fun c : F => c • w₀) := by ext v; simp [eq_comm]
    have hline_card : (Finset.univ.filter fun v₁ : Fin n → F => ∃ c : F, v₁ = c • w₀).card = q := by
      rw [hline, Finset.card_image_of_injective _ fun c₁ c₂ heq => by
        have hsub : (c₁ - c₂) • w₀ = 0 := by rw [sub_smul, sub_eq_zero]; exact heq
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀), Finset.card_univ]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → F)))
      (fun v₁ => ∃ c : F, v₁ = c • w₀)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hline_card] at htot
    have heq : (Finset.univ.filter fun v₁ : Fin n → F => ¬ ∃ c : F, v₁ = c • w₀) = S₁ := by
      ext v; simp [S₁]
    rw [heq, show Fintype.card F = q from rfl] at htot; omega
  have hfiber (v₁ : Fin n → F) (hv₁ : v₁ ∈ S₁) :
      (Finset.univ.filter fun v₂ : Fin n → F => ∀ c₁ c₂ : F, v₂ ≠ c₁ • w₀ + c₂ • v₁).card =
        q ^ n - q ^ 2 := by
    have hv₁' : ∀ c : F, v₁ ≠ c • w₀ := (Finset.mem_filter.mp hv₁).2
    have hplane :
        (Finset.univ.filter fun v₂ : Fin n → F => ∃ c₁ c₂ : F, v₂ = c₁ • w₀ + c₂ • v₁) =
        Finset.univ.image (fun cc : F × F => cc.1 • w₀ + cc.2 • v₁) := by
      ext v; simp [eq_comm, Prod.exists]
    have hinj : Function.Injective (fun cc : F × F => cc.1 • w₀ + cc.2 • v₁) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
      have hsub : (a₂ - b₂) • v₁ = (b₁ - a₁) • w₀ := by
        ext i
        have hi := congrFun heq i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      have h2 : a₂ = b₂ := by
        by_contra hne
        have hne' : a₂ - b₂ ≠ 0 := sub_ne_zero.mpr hne
        have hv : v₁ = ((a₂ - b₂)⁻¹ * (b₁ - a₁)) • w₀ := by
          ext i
          have hi := congrFun hsub i
          simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
          calc v₁ i = (a₂ - b₂)⁻¹ * ((a₂ - b₂) * v₁ i) := by
                rw [← mul_assoc, inv_mul_cancel₀ hne', one_mul]
            _ = (a₂ - b₂)⁻¹ * ((b₁ - a₁) * w₀ i) := by rw [hi]
            _ = (a₂ - b₂)⁻¹ * (b₁ - a₁) * w₀ i := by ring
        exact hv₁' _ hv
      subst h2
      have h1 : (a₁ - b₁) • w₀ = 0 := by
        ext i
        have hi := congrFun hsub i
        simp only [sub_self, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      have ha : a₁ = b₁ := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hw₀)
      subst ha; rfl
    have hplane_card :
        (Finset.univ.filter fun v₂ : Fin n → F => ∃ c₁ c₂ : F, v₂ = c₁ • w₀ + c₂ • v₁).card =
        q ^ 2 := by
      rw [hplane, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, sq]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → F)))
      (fun v₂ => ∃ c₁ c₂ : F, v₂ = c₁ • w₀ + c₂ • v₁)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hplane_card] at htot
    have heq :
        (Finset.univ.filter fun v₂ : Fin n → F => ¬ ∃ c₁ c₂ : F, v₂ = c₁ • w₀ + c₂ • v₁) =
        Finset.univ.filter fun v₂ : Fin n → F => ∀ c₁ c₂ : F, v₂ ≠ c₁ • w₀ + c₂ • v₁ := by
      ext v; simp
    rw [heq, show Fintype.card F = q from rfl] at htot; omega
  have hpart : (indepCompletions n F w₀).card =
      (S₁.sigma fun v₁ =>
        Finset.univ.filter fun v₂ : Fin n → F => ∀ c₁ c₂ : F, v₂ ≠ c₁ • w₀ + c₂ • v₁).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_)
      (fun p₁ _ p₂ _ h => by
        rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2)
      (fun q hq => ⟨(q.1, q.2), ?_, rfl⟩)
    · have hp' := (Finset.mem_filter.mp hp).2
      simp [S₁, hp'.1, hp'.2]
    · simp only [Finset.mem_sigma, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2⟩
  rw [hpart, Finset.card_sigma, Finset.sum_congr rfl hfiber, Finset.sum_const, hS₁_card,
    smul_eq_mul]

/-! ### Horizontal-Plane Error Average and Translation Covariance -/

/-- For every fixed `c ∈ F*`, the average `linePointError` of the horizontal 2-plane
`Π_c = (x₀ + c • v₂, w₀, v₁)` over `(v₁, v₂) ∈ indepCompletions n F w₀` is at most
`101 / 10000`. -/
theorem sum_indepCompletions_horiz_linePointError_le {n : ℕ} (hn : 3 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 < Fintype.card F)
    (x₀ : Fin n → F) {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) {c : F} (hc : c ≠ 0) :
    (∑ vw ∈ indepCompletions n F w₀,
      linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1) (planeG G (x₀ + c • vw.2) w₀ vw.1)) ≤
    (101 / 10000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
  set q := Fintype.card F
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqn_ge_q3 : q ^ 3 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hqn_r : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ n := by exact_mod_cast hqn_ge_q3
  have hqn_gtq2 : q ^ 2 < q ^ n :=
    (Nat.pow_lt_pow_right (by omega) (by norm_num : 2 < 3)).trans_le hqn_ge_q3
  have hqn_gtq : q < q ^ n := by
    calc q = q ^ 1 := (pow_one _).symm
      _ < q ^ 2 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      _ < q ^ n := hqn_gtq2
  have hqn_gt1 : 1 < q ^ n := by omega
  have hnd2_pos : (0 : ℝ) < ((nonzeroDirs 2 F).card : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt (by nlinarith : 1 < q ^ 2)
  have hndn_pos : (0 : ℝ) < ((nonzeroDirs n F).card : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hT_pos : (0 : ℝ) < ((indepCompletions n F w₀).card : ℝ) := by
    rw [card_indepCompletions hn hw₀]
    exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hqn_gtq) (Nat.sub_pos_of_lt hqn_gtq2)
  let errLine (U V : Fin n → F) : ℝ :=
    ((Finset.univ.filter fun t : F => f (U + t • V) ≠ (G U V).eval t).card : ℝ)
  have herr_le_q (U V : Fin n → F) : errLine U V ≤ (q : ℝ) := by
    dsimp only [errLine]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset F) _).trans_eq Finset.card_univ
  have hfixed_r1 (u r : Fin 2 → F) (hr1 : r 1 ≠ 0) :
      (∑ vw ∈ indepCompletions n F w₀,
        errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r)) ≤
      linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) := by
    let ψ : (Fin n → F) × (Fin n → F) → (Fin n → F) × (Fin n → F) :=
      fun vw => (planeMap (x₀ + c • vw.2) w₀ vw.1 u, planeDir w₀ vw.1 r)
    have hmaps : ∀ vw ∈ indepCompletions n F w₀,
        ψ vw ∈ (Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F := by
      intro vw hvw
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro h0
      have hv1 : vw.1 = (-((r 1)⁻¹ * r 0)) • w₀ := by
        ext i
        have hi := congrFun h0 i
        simp only [ψ, planeDir_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          at hi ⊢
        have hmul : r 1 * vw.1 i = -(r 0 * w₀ i) := by linear_combination hi
        calc vw.1 i = (r 1)⁻¹ * (r 1 * vw.1 i) := by rw [← mul_assoc, inv_mul_cancel₀ hr1, one_mul]
          _ = (r 1)⁻¹ * (-(r 0 * w₀ i)) := by rw [hmul]
          _ = -((r 1)⁻¹ * r 0) * w₀ i := by ring
      exact (Finset.mem_filter.mp hvw).2.1 _ hv1
    have hinj : Set.InjOn ψ ↑(indepCompletions n F w₀) := by
      intro a _ b _ heq
      have hdir := congrArg Prod.snd heq
      have hbase := congrArg Prod.fst heq
      have hv1 : a.1 = b.1 := by
        ext i
        have hi := congrFun hdir i
        simp only [ψ, planeDir_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        have hsub : r 1 * (a.1 i - b.1 i) = 0 := by linear_combination hi
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hr1)
      have hv2 : a.2 = b.2 := by
        ext i
        have hi := congrFun hbase i
        simp only [ψ, planeMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1] at hi
        have hsub : c * (a.2 i - b.2 i) = 0 := by linear_combination hi
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hc)
      exact Prod.ext hv1 hv2
    have hsum_img :
        (∑ vw ∈ indepCompletions n F w₀, errLine (ψ vw).1 (ψ vw).2) =
        ∑ UV ∈ (indepCompletions n F w₀).image ψ, errLine UV.1 UV.2 :=
      (Finset.sum_image (f := fun UV : (Fin n → F) × (Fin n → F) => errLine UV.1 UV.2)
        (fun a ha b hb h => hinj ha hb h)).symm
    have hsub : (indepCompletions n F w₀).image ψ ⊆
        (Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F :=
      Finset.image_subset_iff.mpr hmaps
    calc (∑ vw ∈ indepCompletions n F w₀,
            errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r))
        = ∑ UV ∈ (indepCompletions n F w₀).image ψ, errLine UV.1 UV.2 := hsum_img
      _ ≤ ∑ UV ∈ (Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F, errLine UV.1 UV.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ = ∑ U : Fin n → F, ∑ V ∈ nonzeroDirs n F, errLine U V := Finset.sum_product _ _ _
      _ = linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) := by
          rw [linePointError_eq_sum_div]; dsimp only [errLine, q]
          rw [div_mul_cancel₀ _ (by positivity)]
  have hr10_card : ((nonzeroDirs 2 F).filter fun r : Fin 2 → F => r 1 = 0).card = q - 1 := by
    have hbij : ((nonzeroDirs 2 F).filter fun r : Fin 2 → F => r 1 = 0) =
        (Finset.univ.erase (0 : F)).image (fun a : F => fun i : Fin 2 => if i =
          0 then a else 0) := by
      ext r
      simp only [Finset.mem_filter, mem_nonzeroDirs, Finset.mem_univ, Finset.mem_image,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨hr0, hr1⟩
        refine ⟨r 0, ?_, ?_⟩
        · intro h0
          exact hr0 (by
            ext i; fin_cases i
            · exact h0
            · exact hr1)
        · ext i; fin_cases i
          · exact ite_eq_left rfl
          · exact (ite_eq_right (by decide)).trans hr1.symm
      · rintro ⟨a, ha0, rfl⟩
        exact ⟨fun h0 => ha0 (by simpa using congrFun h0 0), ite_eq_right (by decide)⟩
    rw [hbij, Finset.card_image_of_injective _ fun a b hab => by simpa using congrFun hab 0,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have htot :
      (∑ vw ∈ indepCompletions n F w₀, ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F,
        errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r)) ≤
      (q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) *
        (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
      (q ^ 2 : ℝ) * ((q : ℝ) - 1) * (((indepCompletions n F w₀).card : ℝ) * (q : ℝ)) := by
    have hswap :
        (∑ vw ∈ indepCompletions n F w₀, ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F,
          errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r)) =
        ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F, ∑ vw ∈ indepCompletions n F w₀,
          errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hu_bound (u : Fin 2 → F) :
        (∑ r ∈ nonzeroDirs 2 F, ∑ vw ∈ indepCompletions n F w₀,
          errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r)) ≤
        ((nonzeroDirs 2 F).card : ℝ) *
          (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
        ((q : ℝ) - 1) * (((indepCompletions n F w₀).card : ℝ) * (q : ℝ)) := by
      have hpt (r : Fin 2 → F) :
          (∑ vw ∈ indepCompletions n F w₀,
            errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r)) ≤
          linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) +
          if r 1 = 0 then ((indepCompletions n F w₀).card : ℝ) * (q : ℝ) else 0 := by
        by_cases hr1 : r 1 = 0
        · rw [ite_eq_left hr1]
          have h1 : (∑ vw ∈ indepCompletions n F w₀,
              errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r)) ≤
              ((indepCompletions n F w₀).card : ℝ) * (q : ℝ) := by
            calc _ ≤ ∑ _vw ∈ indepCompletions n F w₀, (q : ℝ) :=
                  Finset.sum_le_sum fun _ _ => herr_le_q _ _
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          have hnn : 0 ≤ linePointError f G *
              ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) :=
            mul_nonneg (linePointError_nonneg f G) (by positivity)
          linarith
        · rw [ite_eq_right hr1, add_zero]
          exact hfixed_r1 u r hr1
      calc _ ≤ ∑ r ∈ nonzeroDirs 2 F,
                (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) +
                  if r 1 = 0 then ((indepCompletions n F w₀).card : ℝ) * (q : ℝ) else 0) :=
            Finset.sum_le_sum fun r _ => hpt r
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
              Finset.sum_const, hr10_card, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q),
              Nat.cast_one]
    calc _ ≤ ∑ _u : Fin 2 → F,
              (((nonzeroDirs 2 F).card : ℝ) *
                (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
              ((q : ℝ) - 1) * (((indepCompletions n F w₀).card : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum fun u _ => hu_bound u
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hdenom2_pos : (0 : ℝ) < (q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ) := by
    positivity
  have hlhs_eq :
      (∑ vw ∈ indepCompletions n F w₀,
        linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1) (planeG G (x₀ + c • vw.2) w₀ vw.1)) =
      (∑ vw ∈ indepCompletions n F w₀, ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F,
        errLine (planeMap (x₀ + c • vw.2) w₀ vw.1 u) (planeDir w₀ vw.1 r)) /
      ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun vw _ => ?_
    rw [linePointError_eq_sum_div]; dsimp only [errLine, planeF_apply, planeG_apply, q]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
    congr 2; ext t; simp [planeMap_add_smul]
  rw [hlhs_eq, div_le_iff₀ hdenom2_pos]
  have hT_cast : ((indepCompletions n F w₀).card : ℝ) =
      ((q : ℝ) ^ n - (q : ℝ)) * ((q : ℝ) ^ n - (q : ℝ) ^ 2) := by
    rw [card_indepCompletions hn hw₀, Nat.cast_mul, Nat.cast_sub (le_of_lt hqn_gtq),
      Nat.cast_sub (le_of_lt hqn_gtq2), Nat.cast_pow, Nat.cast_pow]
  have hndn_cast : ((nonzeroDirs n F).card : ℝ) = (q : ℝ) ^ n - 1 := by
    rw [card_nonzeroDirs, Nat.cast_sub (le_of_lt hqn_gt1), Nat.cast_pow, Nat.cast_one]
  have hnd2_cast : ((nonzeroDirs 2 F).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
    rw [card_nonzeroDirs, Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2), Nat.cast_pow, Nat.cast_one]
  have hterm1 :
      linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) ≤
      (1001 / 100000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) * (q : ℝ) := by
    have hrat : (q : ℝ) ^ n * ((q : ℝ) ^ n - 1) ≤
        (1001 / 1000 : ℝ) * (((q : ℝ) ^ n - (q : ℝ)) * ((q : ℝ) ^ n - (q : ℝ) ^ 2)) := by
      have hq3_eq : (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * (q : ℝ) := by ring
      have h1 : (q : ℝ) ^ 2 * 30000 ≤ (q : ℝ) ^ n := by nlinarith only [hq_r, hqn_r, hq3_eq]
      have h2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_r]
      nlinarith only [h1, h2, hq_r]
    rw [hT_cast, hndn_cast]
    have hnn := linePointError_nonneg f G
    have hmul : linePointError f G * ((q : ℝ) ^ n * ((q : ℝ) ^ n - 1)) ≤
        (1 / 100 : ℝ) *
          ((1001 / 1000 : ℝ) * (((q : ℝ) ^ n - (q : ℝ)) * ((q : ℝ) ^ n - (q : ℝ) ^ 2))) :=
      mul_le_mul hδ hrat (by nlinarith) (by norm_num)
    nlinarith
  have hterm2 :
      (q ^ 2 : ℝ) * ((q : ℝ) - 1) * (((indepCompletions n F w₀).card : ℝ) * (q : ℝ)) ≤
      (1 / 30000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) *
        ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) := by
    rw [hnd2_cast]
    have hfac : (q : ℝ) ^ 2 - 1 = ((q : ℝ) - 1) * ((q : ℝ) + 1) := by ring
    rw [hfac]
    have hstep : (q : ℝ) - 1 ≤ (1 / 30000 : ℝ) * (((q : ℝ) - 1) * ((q : ℝ) + 1)) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep
      (show (0 : ℝ) ≤ (q : ℝ) ^ 2 * ((indepCompletions n F w₀).card : ℝ) * (q : ℝ) by positivity)
    linarith
  have hscale1 :
      (q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) *
        (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) ≤
      (1001 / 100000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) *
        ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hterm1
      (show (0 : ℝ) ≤ (q : ℝ) ^ 2 * ((nonzeroDirs 2 F).card : ℝ) by positivity)
    linarith
  have hmul_rhs : ((1001 / 100000 : ℝ) + (1 / 30000 : ℝ)) *
        ((indepCompletions n F w₀).card : ℝ) *
        ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) ≤
      (101 / 10000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) *
        ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) := by
    have hpos : (0 : ℝ) ≤ ((indepCompletions n F w₀).card : ℝ) *
        ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) := by positivity
    nlinarith
  linarith

/-- Translation invariance of `linePointError` along the first plane direction `v`. -/
theorem linePointError_plane_shift0 {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (x v w : Fin n → F) (t : F) :
    linePointError (planeF f (x + t • v) v w) (planeG G (x + t • v) v w) =
      linePointError (planeF f x v w) (planeG G x v w) := by
  rw [linePointError_eq_sum_div, linePointError_eq_sum_div]
  congr 1
  let e₀ : Fin 2 → F := fun i => if i = 0 then t else 0
  have hmap (u : Fin 2 → F) : planeMap (x + t • v) v w u = planeMap x v w (u + e₀) := by
    ext i
    have he0 : e₀ 0 = t := ite_eq_left rfl
    have he1 : e₀ 1 = 0 := ite_eq_right (by decide)
    simp only [planeMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he0, he1]; ring
  have hterm (u r : Fin 2 → F) :
      (Finset.univ.filter fun s : F =>
        planeF f (x + t • v) v w (u + s • r) ≠ (planeG G (x + t • v) v w u r).eval s).card =
      (Finset.univ.filter fun s : F =>
        planeF f x v w ((u + e₀) + s • r) ≠ (planeG G x v w (u + e₀) r).eval s).card := by
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, planeF_apply, planeG_apply,
      planeMap_add_smul, hmap, add_right_comm]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addRight e₀)
    (fun u => ∑ r ∈ nonzeroDirs 2 F, ((Finset.univ.filter fun s : F =>
      planeF f x v w ((u + e₀) + s • r) ≠ (planeG G x v w (u + e₀) r).eval s).card : ℝ))
    (fun u' => ∑ r ∈ nonzeroDirs 2 F, ((Finset.univ.filter fun s : F =>
      planeF f x v w (u' + s • r) ≠ (planeG G x v w u' r).eval s).card : ℝ))
    (fun _ => rfl)

/-- Translation covariance of `planePoly` along the first plane direction `v`. -/
theorem eval_planePoly_shift0 {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    (x v w : Fin n → F) (t : F) (hgood : GoodPlane f G x v w) (z : Fin 2 → F) :
    MvPolynomial.eval z (planePoly f G d (x + t • v) v w) =
      MvPolynomial.eval (Fin.cases (z 0 + t) fun _ => z 1) (planePoly f G d x v w) := by
  have hgood' : GoodPlane f G (x + t • v) v w := by
    rw [goodPlane_iff] at hgood ⊢
    rwa [linePointError_plane_shift0]
  obtain ⟨hdeg1, herr1⟩ := planePoly_spec hd hG hq hgood'
  obtain ⟨hdeg2, herr2⟩ := planePoly_spec hd hG hq hgood
  let Lmap : Fin 2 → MvPolynomial (Fin 2) F :=
    fun i => if i = 0 then MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X 1
  let P_shift : MvPolynomial (Fin 2) F := MvPolynomial.aeval Lmap (planePoly f G d x v w)
  have hshift_eval (u : Fin 2 → F) :
      MvPolynomial.eval u P_shift =
        MvPolynomial.eval (Fin.cases (u 0 + t) fun _ => u 1) (planePoly f G d x v w) := by
    rw [show P_shift = MvPolynomial.aeval Lmap (planePoly f G d x v w) from rfl, eval_aeval_mv]
    refine congrArg (fun z => MvPolynomial.eval z _) ?_
    ext i; fin_cases i
    · change MvPolynomial.eval u (MvPolynomial.X 0 + MvPolynomial.C t) = u 0 + t; simp
    · change MvPolynomial.eval u (MvPolynomial.X 1) = u 1; simp
  have hshift_deg : P_shift.totalDegree ≤ d := by
    have hL (i : Fin 2) : (Lmap i).totalDegree ≤ 1 := by
      fin_cases i
      · change (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C t).totalDegree ≤ 1
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp [MvPolynomial.totalDegree_X]
        · simp [MvPolynomial.totalDegree_C]
      · change (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1
        simp [MvPolynomial.totalDegree_X]
    exact (totalDegree_aeval_linear_le Lmap hL _).trans hdeg2
  have hshift_err :
      pointError (planeF f (x + t • v) v w) (fun u => MvPolynomial.eval u P_shift) =
      pointError (planeF f x v w) (fun u => MvPolynomial.eval u (planePoly f G d x v w)) := by
    rw [pointError_eq_card_div, pointError_eq_card_div]
    congr 1; congr 1
    let e₀ : Fin 2 → F := fun i => if i = 0 then t else 0
    have he0 : e₀ 0 = t := ite_eq_left rfl
    have he1 : e₀ 1 = 0 := ite_eq_right (by decide)
    have hvec (u : Fin 2 → F) : Fin.cases (u 0 + t) (fun _ => u 1) = u + e₀ := by
      ext i; fin_cases i
      · change u 0 + t = u 0 + e₀ 0; rw [he0]
      · change u 1 = u 1 + e₀ 1; rw [he1, add_zero]
    refine Finset.card_bij (fun u _ => u + e₀) (fun u hu => ?_)
      (fun _ _ _ _ h => add_right_cancel h) (fun u' hu' => ⟨u' - e₀, ?_, sub_add_cancel u' e₀⟩)
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpm : planeMap (x + t • v) v w u = planeMap x v w (u + e₀) := by
        ext i; simp only [planeMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he0, he1]; ring
      simpa only [planeF_apply, hpm, hshift_eval, hvec] using hu.2
    · rw [Finset.mem_filter] at hu' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpm : planeMap (x + t • v) v w (u' - e₀) = planeMap x v w u' := by
        ext i; simp only [planeMap_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          he0, he1]; ring
      simpa only [planeF_apply, hpm, hshift_eval, hvec, sub_add_cancel] using hu'.2
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hd_div : (d : ℝ) / (Fintype.card F : ℝ) < 1 / 10 := by
    rw [div_lt_iff₀ hq_pos]
    have : 30000 * (d : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
    linarith
  have heq : planePoly f G d (x + t • v) v w = P_shift := by
    refine bivariate_poly_unique (g := planeF f (x + t • v) v w) hdeg1 hshift_deg ?_
    rw [hshift_err]
    rw [goodPlane_iff] at hgood hgood'
    linarith
  rw [heq, hshift_eval]

/-- Disjointness inequality on any 2-plane `(x, v, w)`:
`1_{¬GoodPlane} + 10 * 1_{GoodPlane} * pointError(planeF, planePoly) ≤ (21 / 2) * linePointError`.
-/
theorem plane_disjoint_bound {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    (x v w : Fin n → F) :
    (@ite _ (GoodPlane f G x v w) (Classical.propDecidable _) (0 : ℝ) 1) +
      10 * (@ite _ (GoodPlane f G x v w) (Classical.propDecidable _)
        (pointError (planeF f x v w) (fun z => MvPolynomial.eval z (planePoly f G d x v w)))
        0) ≤
    (21 / 2 : ℝ) * linePointError (planeF f x v w) (planeG G x v w) := by
  classical
  by_cases hg : GoodPlane f G x v w
  · simp only [hg, ↓reduceIte, zero_add]
    have hpe := (planePoly_spec hd hG hq hg).2
    linarith
  · simp only [hg, ↓reduceIte, mul_zero, add_zero]
    rw [goodPlane_iff] at hg
    linarith

/-- Single-column error average along `a = a₀` on horizontal planes `Π_c` (`c ∈ F*`). -/
theorem sum_indepCompletions_horiz_slice_err_le {n d : ℕ} (hn : 3 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F)
    (x₀ : Fin n → F) {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) (a₀ : F) {c : F} (hc : c ≠ 0) :
    (∑ vw ∈ indepCompletions n F w₀,
      @ite _ (GoodPlane f G (x₀ + c • vw.2) w₀ vw.1) (Classical.propDecidable _)
        (((Finset.univ.filter fun b : F =>
          f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
            MvPolynomial.eval (Fin.cases a₀ fun _ => b)
              (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ))
        0) ≤
    (Fintype.card F : ℝ) * (21 / 20 : ℝ) * (101 / 10000 : ℝ) *
      ((indepCompletions n F w₀).card : ℝ) := by
  classical
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hshift_eq (t : F) :
      (∑ vw ∈ indepCompletions n F w₀,
        if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
          ((Finset.univ.filter fun b : F =>
            f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
              MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
        else 0) =
      ∑ vw ∈ indepCompletions n F w₀,
        if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
          ((Finset.univ.filter fun b : F =>
            f (x₀ + (a₀ + t) • w₀ + b • vw.1 + c • vw.2) ≠
              MvPolynomial.eval (Fin.cases (a₀ + t) fun _ => b)
                (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
        else 0 := by
    let τ : {vw // vw ∈ indepCompletions n F w₀} ≃ {vw // vw ∈ indepCompletions n F w₀} :=
      { toFun := fun vw => ⟨(vw.1.1, vw.1.2 + (t * c⁻¹) • w₀), by
          have hm := (Finset.mem_filter.mp vw.2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1,
            fun c₁ c₂ heq => hm.2 (c₁ - t * c⁻¹) c₂ ?_⟩
          ext i; have hi := congrFun heq i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination hi⟩
        invFun := fun vw => ⟨(vw.1.1, vw.1.2 - (t * c⁻¹) • w₀), by
          have hm := (Finset.mem_filter.mp vw.2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1,
            fun c₁ c₂ heq => hm.2 (c₁ + t * c⁻¹) c₂ ?_⟩
          ext i; have hi := congrFun heq i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination hi⟩
        left_inv := fun vw => Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))
        right_inv := fun vw => Subtype.ext (Prod.ext rfl (sub_add_cancel _ _)) }
    rw [← Finset.sum_coe_sort (indepCompletions n F w₀)
          (fun vw => if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
            ((Finset.univ.filter fun b : F =>
              f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
                MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                  (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ) else 0),
      ← Fintype.sum_equiv τ
        (fun vw => if GoodPlane f G (x₀ + c • vw.1.2) w₀ vw.1.1 then
          ((Finset.univ.filter fun b : F =>
            f (x₀ + (a₀ + t) • w₀ + b • vw.1.1 + c • vw.1.2) ≠
              MvPolynomial.eval (Fin.cases (a₀ + t) fun _ => b)
                (planePoly f G d (x₀ + c • vw.1.2) w₀ vw.1.1)).card : ℝ) else 0)
        (fun vw => if GoodPlane f G (x₀ + c • vw.1.2) w₀ vw.1.1 then
          ((Finset.univ.filter fun b : F =>
            f (x₀ + a₀ • w₀ + b • vw.1.1 + c • vw.1.2) ≠
              MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                (planePoly f G d (x₀ + c • vw.1.2) w₀ vw.1.1)).card : ℝ) else 0)
        (fun vw => ?_),
      Finset.sum_coe_sort (indepCompletions n F w₀)
        (fun vw => if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
          ((Finset.univ.filter fun b : F =>
            f (x₀ + (a₀ + t) • w₀ + b • vw.1 + c • vw.2) ≠
              MvPolynomial.eval (Fin.cases (a₀ + t) fun _ => b)
                (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ) else 0)]
    have hbase : x₀ + c • (vw.1.2 + (t * c⁻¹) • w₀) = (x₀ + c • vw.1.2) + t • w₀ := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hc' : c * (t * c⁻¹) = t := by
        rw [← mul_assoc, mul_comm c t, mul_assoc, mul_inv_cancel₀ hc, mul_one]
      linear_combination w₀ i * hc'
    have hgood_iff :
        GoodPlane f G (x₀ + c • (vw.1.2 + (t * c⁻¹) • w₀)) w₀ vw.1.1 ↔
        GoodPlane f G (x₀ + c • vw.1.2) w₀ vw.1.1 := by
      rw [hbase, goodPlane_iff, goodPlane_iff, linePointError_plane_shift0]
    by_cases hg : GoodPlane f G (x₀ + c • vw.1.2) w₀ vw.1.1
    · have hg' : GoodPlane f G (x₀ + c • (vw.1.2 + (t * c⁻¹) • w₀)) w₀ vw.1.1 := hgood_iff.mpr hg
      simp only [τ, Equiv.coe_fn_mk, hg, hg', ↓reduceIte]
      congr 2; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbase, eval_planePoly_shift0 hd hG hq (x₀ + c • vw.1.2) w₀ vw.1.1 t hg]
      have hpt : x₀ + a₀ • w₀ + b • vw.1.1 + c • (vw.1.2 + (t * c⁻¹) • w₀) =
          x₀ + (a₀ + t) • w₀ + b • vw.1.1 + c • vw.1.2 := by
        ext i; have hi := congrFun hbase i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      rw [hpt]
      have hvec : (Fin.cases ((Fin.cases a₀ (fun _ => b) : Fin 2 → F) 0 + t)
          fun _ => (Fin.cases a₀ (fun _ => b) : Fin 2 → F) 1 : Fin 2 → F) =
          (Fin.cases (a₀ + t) fun _ => b) := by
        ext i; fin_cases i <;> rfl
      rw [hvec]
    · have hg' : ¬ GoodPlane f G (x₀ + c • (vw.1.2 + (t * c⁻¹) • w₀)) w₀ vw.1.1 :=
        fun h => hg (hgood_iff.mp h)
      simp only [τ, Equiv.coe_fn_mk, hg, hg', ↓reduceIte]
  have hmul :
      (q : ℝ) * (∑ vw ∈ indepCompletions n F w₀,
        if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
          ((Finset.univ.filter fun b : F =>
            f (x₀ + a₀ • w₀ + b • vw.1 + c • vw.2) ≠
              MvPolynomial.eval (Fin.cases a₀ fun _ => b)
                (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
        else 0) ≤
      (q : ℝ) * ((q : ℝ) * (21 / 20 : ℝ) * (101 / 10000 : ℝ) *
        ((indepCompletions n F w₀).card : ℝ)) := by
    calc (q : ℝ) * _
        = ∑ t : F, ∑ vw ∈ indepCompletions n F w₀,
            if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
              ((Finset.univ.filter fun b : F =>
                f (x₀ + (a₀ + t) • w₀ + b • vw.1 + c • vw.2) ≠
                  MvPolynomial.eval (Fin.cases (a₀ + t) fun _ => b)
                    (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
            else 0 := by
          dsimp only [q]
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun t _ => hshift_eq t
      _ = ∑ vw ∈ indepCompletions n F w₀, ∑ t : F,
            if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
              ((Finset.univ.filter fun b : F =>
                f (x₀ + (a₀ + t) • w₀ + b • vw.1 + c • vw.2) ≠
                  MvPolynomial.eval (Fin.cases (a₀ + t) fun _ => b)
                    (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)
            else 0 := Finset.sum_comm
      _ ≤ ∑ vw ∈ indepCompletions n F w₀,
            (q : ℝ) ^ 2 * ((21 / 20 : ℝ) *
              linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
                (planeG G (x₀ + c • vw.2) w₀ vw.1)) := by
          refine Finset.sum_le_sum fun vw _ => ?_
          by_cases hg : GoodPlane f G (x₀ + c • vw.2) w₀ vw.1
          · simp only [hg, ↓reduceIte]
            have hsum_eq :
                (∑ t : F, ((Finset.univ.filter fun b : F =>
                  f (x₀ + (a₀ + t) • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases (a₀ + t) fun _ => b)
                      (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)) =
                (q : ℝ) ^ 2 * pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
                  (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)) := by
              rw [pointError_eq_card_div]; dsimp only [q]; rw [mul_div_cancel₀ _ (by positivity)]
              rw [Fintype.sum_equiv (Equiv.addLeft a₀)
                (fun t => ((Finset.univ.filter fun b : F =>
                  f (x₀ + (a₀ + t) • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases (a₀ + t) fun _ => b)
                      (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ))
                (fun a => ((Finset.univ.filter fun b : F =>
                  f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases a fun _ => b)
                      (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ))
                (fun _ => rfl)]
              have hnat :
                  (∑ a : F, (Finset.univ.filter fun b : F =>
                    f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
                      MvPolynomial.eval (Fin.cases a fun _ => b)
                        (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card) =
                  (Finset.univ.filter fun z : Fin 2 → F =>
                    planeF f (x₀ + c • vw.2) w₀ vw.1 z ≠
                      MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card := by
                simp only [Finset.card_filter]
                rw [← Fintype.sum_prod_type (fun p : F × F =>
                  if f (x₀ + p.1 • w₀ + p.2 • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases p.1 fun _ => p.2)
                      (planePoly f G d (x₀ + c • vw.2) w₀ vw.1) then 1 else 0)]
                let e2 : F × F ≃ (Fin 2 → F) :=
                  { toFun := fun p => Fin.cases p.1 fun _ => p.2
                    invFun := fun z => (z 0, z 1)
                    left_inv := fun ⟨_, _⟩ => rfl
                    right_inv := fun z => by ext i; fin_cases i <;> rfl }
                refine Fintype.sum_equiv e2 _ _ fun ⟨a, b⟩ => ?_
                have hpt : x₀ + a • w₀ + b • vw.1 + c • vw.2 =
                    planeMap (x₀ + c • vw.2) w₀ vw.1 (Fin.cases a fun _ => b) := by
                  ext i
                  have h0 : (Fin.cases a (fun _ => b) : Fin 2 → F) 0 = a := rfl
                  have h1 : (Fin.cases a (fun _ => b) : Fin 2 → F) 1 = b := rfl
                  simp only [planeMap_apply, h0, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
                dsimp only [e2, Equiv.coe_fn_mk, planeF_apply]; rw [hpt]
                exact if_congr Iff.rfl rfl rfl
              exact_mod_cast hnat
            rw [hsum_eq]
            exact mul_le_mul_of_nonneg_left (planePoly_spec hd hG hq hg).2 (by positivity)
          · simp only [hg, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (linePointError_nonneg _ _))
      _ = (q : ℝ) ^ 2 * (21 / 20 : ℝ) * ∑ vw ∈ indepCompletions n F w₀,
            linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
              (planeG G (x₀ + c • vw.2) w₀ vw.1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          have havg := sum_indepCompletions_horiz_linePointError_le hn hδ hq_big x₀ hw₀ hc
          nlinarith [pow_pos hq_pos 2]
  exact le_of_mul_le_mul_left hmul hq_pos

/-! ### 3-Space Slice Sets, Budget `sliceW`, and Extraction -/

/-- Good vertical 2-planes along `x₀ + a • w₀` for a 3-space `(v₁, v₂)`. -/
@[expose] noncomputable def sliceSX {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) : Finset F :=
  @Finset.filter _ (fun a : F => GoodPlane f G (x₀ + a • w₀) vw.1 vw.2) (Classical.decPred _)
    Finset.univ

/-- Good horizontal 2-planes along `x₀ + c • v₂` (`c ∈ F*`) for a 3-space `(v₁, v₂)`. -/
@[expose] noncomputable def sliceSY {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) : Finset F :=
  @Finset.filter _ (fun c : F => GoodPlane f G (x₀ + c • vw.2) w₀ vw.1) (Classical.decPred _)
    (Finset.univ.erase (0 : F))

theorem sliceSY_eq {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) :
    sliceSY f G x₀ w₀ vw =
      @Finset.filter _ (fun c : F => GoodPlane f G (x₀ + c • vw.2) w₀ vw.1) (Classical.decPred _)
        (Finset.univ.erase (0 : F)) := rfl

theorem mem_sliceSY {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    {x₀ w₀ : Fin n → F} {vw : (Fin n → F) × (Fin n → F)} {c : F} :
    c ∈ sliceSY f G x₀ w₀ vw ↔ c ≠ 0 ∧ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 := by
  classical
  simp [sliceSY]

/-- 3D disagreement pairs `(a, c) ∈ sliceSX × sliceSY` where the vertical and horizontal
`planePoly`s disagree on their shared intersection line. -/
@[expose] noncomputable def sliceB3D {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (d : ℕ) (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) : Finset (F × F) :=
  (sliceSX f G x₀ w₀ vw ×ˢ sliceSY f G x₀ w₀ vw).filter fun ac =>
    ∃ b : F,
      MvPolynomial.eval (Fin.cases b fun _ => ac.2)
        (planePoly f G d (x₀ + ac.1 • w₀) vw.1 vw.2) ≠
      MvPolynomial.eval (Fin.cases ac.1 fun _ => b)
        (planePoly f G d (x₀ + ac.2 • vw.2) w₀ vw.1)

/-- Combined 3-space quality budget `W(v₁, v₂)`. -/
@[expose] noncomputable def sliceW {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (d : ℕ) (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) : ℝ :=
  (((@Finset.filter _ (fun a : F => ¬ GoodPlane f G (x₀ + a • w₀) vw.1 vw.2)
    (fun _ => @instDecidableNot _ (Classical.propDecidable _)) Finset.univ).card : ℝ) /
    (Fintype.card F : ℝ)) +
  ((((@Finset.filter _ (fun c : F => ¬ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1)
    (fun _ => @instDecidableNot _ (Classical.propDecidable _))
    (Finset.univ.erase (0 : F))).card : ℝ) / ((Fintype.card F : ℝ) - 1))) +
  (99 / 10 : ℝ) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ) /
    ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1))

theorem sliceW_nonneg {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (d : ℕ) (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) :
    0 ≤ sliceW f G d x₀ w₀ vw := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    linarith
  unfold sliceW; positivity

/-- Ratio `|indepPairs n F| ≤ (1001 / 1000) * |indepCompletions n F w₀|`. -/
theorem card_indepPairs_le_sliceT {n : ℕ} (hn : 3 ≤ n) {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hq : 30000 < Fintype.card F)
    {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) :
    ((indepPairs n F).card : ℝ) ≤ (1001 / 1000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
  set q := Fintype.card F
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqn_ge_q3 : q ^ 3 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hqn_r : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ n := by exact_mod_cast hqn_ge_q3
  have hqn_gtq2 : q ^ 2 < q ^ n :=
    (Nat.pow_lt_pow_right (by omega) (by norm_num : 2 < 3)).trans_le hqn_ge_q3
  have hqn_gtq : q < q ^ n := by
    calc q = q ^ 1 := (pow_one _).symm
      _ < q ^ 2 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      _ < q ^ n := hqn_gtq2
  have hqn_gt1 : 1 < q ^ n := by omega
  rw [card_indepPairs (by omega), card_indepCompletions hn hw₀]
  have hc1 : (((q ^ n - 1) * (q ^ n - q) : ℕ) : ℝ) =
      ((q : ℝ) ^ n - 1) * ((q : ℝ) ^ n - (q : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hqn_gt1), Nat.cast_sub (le_of_lt hqn_gtq),
      Nat.cast_pow, Nat.cast_one]
  have hc2 : (((q ^ n - q) * (q ^ n - q ^ 2) : ℕ) : ℝ) =
      ((q : ℝ) ^ n - (q : ℝ)) * ((q : ℝ) ^ n - (q : ℝ) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hqn_gtq), Nat.cast_sub (le_of_lt hqn_gtq2),
      Nat.cast_pow, Nat.cast_pow]
  rw [hc1, hc2]
  have hq3_eq : (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * (q : ℝ) := by ring
  have h2 : (q : ℝ) ^ 2 * 30000 ≤ (q : ℝ) ^ n := by nlinarith only [hq_r, hqn_r, hq3_eq]
  have hsub : (0 : ℝ) < (q : ℝ) ^ n - (q : ℝ) := by nlinarith only [hq_r, h2]
  have h1 : (q : ℝ) ^ n - 1 ≤ (1001 / 1000 : ℝ) * ((q : ℝ) ^ n - (q : ℝ) ^ 2) := by
    nlinarith only [hq_r, h2]
  nlinarith only [hsub, h1]

/-- Vertical matching-plane failure density over `indepCompletions n F w₀`. -/
theorem slice_vert_match_le {n d : ℕ} (hn : 3 ≤ n) {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F)
    (x₀ : Fin n → F) {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) (a : F) :
    ((@Finset.filter _ (fun vw : (Fin n → F) × (Fin n → F) =>
      ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2)
      (fun _ => @instDecidableNot _ (Classical.propDecidable _))
      (indepCompletions n F w₀)).card : ℝ) ≤
    (1642 / 10000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
  classical
  have hsub : ((indepCompletions n F w₀).filter fun vw =>
        ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2) ⊆
      (indepPairs n F).filter fun vw => ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2 :=
    Finset.filter_subset_filter _ (indepCompletions_subset_indepPairs w₀)
  have h1 : (((indepCompletions n F w₀).filter fun vw =>
        ¬ GoodPlaneMatch f G d (x₀ + a • w₀) vw.1 vw.2).card : ℝ) ≤
      (164 / 1000 : ℝ) * ((indepPairs n F).card : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (selfCorrect_densities hn hd hG hδ hq (x₀ + a • w₀)).1
  have hip := card_indepPairs_le_sliceT hn (by omega) hw₀
  nlinarith

/-- Vertical `linePointError` average over `indepCompletions n F w₀`. -/
theorem slice_vert_lpe_le {n : ℕ} (hn : 3 ≤ n) {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 < Fintype.card F)
    (x₀ : Fin n → F) {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) (a : F) :
    (∑ vw ∈ indepCompletions n F w₀, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
      (planeG G (x₀ + a • w₀) vw.1 vw.2)) ≤
    (1012 / 100000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
  set q := Fintype.card F
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqn_r : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) hn
  have h1 : (∑ vw ∈ indepCompletions n F w₀, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
        (planeG G (x₀ + a • w₀) vw.1 vw.2)) ≤
      ∑ vw ∈ indepPairs n F, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
        (planeG G (x₀ + a • w₀) vw.1 vw.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (indepCompletions_subset_indepPairs w₀)
      fun _ _ _ => linePointError_nonneg _ _
  have h2 := sum_indepPairs_linePointError_le (by omega) f G (x₀ + a • w₀)
  have hratio : (q ^ n : ℝ) / ((q ^ n : ℝ) - (q : ℝ)) ≤ 1001 / 1000 := by
    have hq3_eq : (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
    have hq3_gt : (q : ℝ) * 1001 ≤ (q : ℝ) ^ 3 := by rw [hq3_eq]; nlinarith only [hq_r]
    have hsub : (0 : ℝ) < (q ^ n : ℝ) - (q : ℝ) := by linarith only [hq3_gt, hqn_r, hq_pos]
    rw [div_le_iff₀ hsub]; linarith only [hq3_gt, hqn_r, hq_pos]
  have hinvq : 1 / (q : ℝ) ≤ 1 / 30000 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
  have hnn := linePointError_nonneg f G
  have hcoeff : ((q ^ n : ℝ) / ((q ^ n : ℝ) - (q : ℝ))) * linePointError f G + 1 / (q : ℝ) ≤
      101 / 10000 := by
    have := mul_le_mul hratio hδ hnn (by norm_num)
    linarith
  have hip_nn : (0 : ℝ) ≤ ((indepPairs n F).card : ℝ) := Nat.cast_nonneg _
  have h3 := h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcoeff hip_nn))
  have hip := card_indepPairs_le_sliceT hn hq hw₀
  nlinarith

/-- Every 3D disagreement pair `(a, c) ∈ sliceB3D` causes at least `|F| - d` point errors along
the shared line `b ↦ x₀ + a • w₀ + b • v₁ + c • v₂`. -/
theorem line_disagreement_le {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) (a c : F)
    (hac : (a, c) ∈ sliceB3D f G d x₀ w₀ vw) :
    Fintype.card F - d ≤
    (Finset.univ.filter fun b : F =>
      f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
        MvPolynomial.eval (Fin.cases b fun _ => c)
          (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card +
    (Finset.univ.filter fun b : F =>
      f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
        MvPolynomial.eval (Fin.cases a fun _ => b)
          (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card := by
  classical
  have hm := Finset.mem_filter.mp hac
  have haS : a ∈ sliceSX f G x₀ w₀ vw := (Finset.mem_product.mp hm.1).1
  have hcS : c ∈ sliceSY f G x₀ w₀ vw := (Finset.mem_product.mp hm.1).2
  obtain ⟨b₀, hb₀⟩ := hm.2
  let p₁ : Polynomial F :=
    (planePoly f G d (x₀ + a • w₀) vw.1 vw.2).restrictAffineLine
      (Fin.cases 0 fun _ => c) (Fin.cases 1 fun _ => 0)
  let p₂ : Polynomial F :=
    (planePoly f G d (x₀ + c • vw.2) w₀ vw.1).restrictAffineLine
      (Fin.cases a fun _ => 0) (Fin.cases 0 fun _ => 1)
  have hp₁_eval (b : F) : p₁.eval b =
      MvPolynomial.eval (Fin.cases b fun _ => c) (planePoly f G d (x₀ + a • w₀) vw.1 vw.2) := by
    dsimp only [p₁]; rw [MvPolynomial.eval_restrictAffineLine]
    refine congrArg (fun z => MvPolynomial.eval z _) ?_
    ext i; fin_cases i
    · change (0 : F) + b * 1 = b; ring
    · change c + b * 0 = c; ring
  have hp₂_eval (b : F) : p₂.eval b =
      MvPolynomial.eval (Fin.cases a fun _ => b) (planePoly f G d (x₀ + c • vw.2) w₀ vw.1) := by
    dsimp only [p₂]; rw [MvPolynomial.eval_restrictAffineLine]
    refine congrArg (fun z => MvPolynomial.eval z _) ?_
    ext i; fin_cases i
    · change a + b * 0 = a; ring
    · change (0 : F) + b * 1 = b; ring
  have hp₁_deg : p₁.natDegree ≤ d :=
    (MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans
      (planePoly_spec hd hG hq (Finset.mem_filter.mp haS).2).1
  have hp₂_deg : p₂.natDegree ≤ d :=
    (MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans
      (planePoly_spec hd hG hq (Finset.mem_filter.mp hcS).2).1
  have hne : p₁ - p₂ ≠ 0 := fun h0 => hb₀ (by
    have := congrArg (Polynomial.eval b₀) h0
    rwa [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero, hp₁_eval, hp₂_eval] at this)
  have hroots : (Finset.univ.filter fun b : F => p₁.eval b = p₂.eval b).card ≤ d := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := p₁ - p₂) ?_).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hp₁_deg hp₂_deg))
    intro b hb
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hb).2
  have hsub : (Finset.univ : Finset F) ⊆
      (Finset.univ.filter fun b : F =>
        f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠ p₁.eval b) ∪
      (Finset.univ.filter fun b : F =>
        f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠ p₂.eval b) ∪
      (Finset.univ.filter fun b : F => p₁.eval b = p₂.eval b) := by
    intro b _
    by_cases h1 : f (x₀ + a • w₀ + b • vw.1 + c • vw.2) = p₁.eval b
    · by_cases h2 : f (x₀ + a • w₀ + b • vw.1 + c • vw.2) = p₂.eval b
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm.trans h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hcov : Fintype.card F ≤ (Finset.univ.filter fun b : F =>
        f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠ p₁.eval b).card +
      (Finset.univ.filter fun b : F =>
        f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠ p₂.eval b).card + d := by
    calc Fintype.card F = (Finset.univ : Finset F).card := Finset.card_univ.symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
          (Nat.add_le_add_left hroots _)
  simp_rw [hp₁_eval, hp₂_eval] at hcov
  omega

/-- Average of the 3-space quality budget `sliceW` over `indepCompletions n F w₀` is at most
`215 / 1000`. -/
theorem sliceW_avg_le {n d : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 1 / 100) (hq : 30000 * d < Fintype.card F)
    (x₀ : Fin n → F) {w₀ : Fin n → F} (hw₀ : w₀ ≠ 0) :
    (∑ vw ∈ indepCompletions n F w₀, sliceW f G d x₀ w₀ vw) ≤
      (215 / 1000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
  classical
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hd_r : 30000 * (d : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) - (d : ℝ) := by linarith
  let Fstar : Finset F := Finset.univ.erase 0
  have hFstar_r : (Fstar.card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hW_pt (vw : (Fin n → F) × (Fin n → F)) :
      sliceW f G d x₀ w₀ vw ≤ (21 / 2 : ℝ) *
        ((∑ a : F, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
            (planeG G (x₀ + a • w₀) vw.1 vw.2)) / (q : ℝ) +
          (∑ c ∈ Fstar, linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
            (planeG G (x₀ + c • vw.2) w₀ vw.1)) / ((q : ℝ) - 1)) := by
    have hB_bound :
        ((q : ℝ) - (d : ℝ)) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ) ≤
        (q : ℝ) ^ 2 * (∑ a ∈ sliceSX f G x₀ w₀ vw,
          pointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
            (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2))) +
        (q : ℝ) ^ 2 * (∑ c ∈ sliceSY f G x₀ w₀ vw,
          pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
            (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1))) := by
      have hnat : (q - d) * (sliceB3D f G d x₀ w₀ vw).card ≤
          (∑ a ∈ sliceSX f G x₀ w₀ vw, (Finset.univ.filter fun z : Fin 2 → F =>
            planeF f (x₀ + a • w₀) vw.1 vw.2 z ≠
              MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card) +
          (∑ c ∈ sliceSY f G x₀ w₀ vw, (Finset.univ.filter fun z : Fin 2 → F =>
            planeF f (x₀ + c • vw.2) w₀ vw.1 z ≠
              MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card) := by
        calc (q - d) * (sliceB3D f G d x₀ w₀ vw).card
            = ∑ _ac ∈ sliceB3D f G d x₀ w₀ vw, (q - d) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ ac ∈ sliceB3D f G d x₀ w₀ vw,
                ((Finset.univ.filter fun b : F =>
                  f (x₀ + ac.1 • w₀ + b • vw.1 + ac.2 • vw.2) ≠
                    MvPolynomial.eval (Fin.cases b fun _ => ac.2)
                      (planePoly f G d (x₀ + ac.1 • w₀) vw.1 vw.2)).card +
                (Finset.univ.filter fun b : F =>
                  f (x₀ + ac.1 • w₀ + b • vw.1 + ac.2 • vw.2) ≠
                    MvPolynomial.eval (Fin.cases ac.1 fun _ => b)
                      (planePoly f G d (x₀ + ac.2 • vw.2) w₀ vw.1)).card) :=
              Finset.sum_le_sum fun ac hac => line_disagreement_le hd hG hq x₀ w₀ vw ac.1 ac.2 hac
          _ ≤ ∑ ac ∈ sliceSX f G x₀ w₀ vw ×ˢ sliceSY f G x₀ w₀ vw,
                ((Finset.univ.filter fun b : F =>
                  f (x₀ + ac.1 • w₀ + b • vw.1 + ac.2 • vw.2) ≠
                    MvPolynomial.eval (Fin.cases b fun _ => ac.2)
                      (planePoly f G d (x₀ + ac.1 • w₀) vw.1 vw.2)).card +
                (Finset.univ.filter fun b : F =>
                  f (x₀ + ac.1 • w₀ + b • vw.1 + ac.2 • vw.2) ≠
                    MvPolynomial.eval (Fin.cases ac.1 fun _ => b)
                      (planePoly f G d (x₀ + ac.2 • vw.2) w₀ vw.1)).card) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (∑ a ∈ sliceSX f G x₀ w₀ vw, ∑ c ∈ sliceSY f G x₀ w₀ vw,
                (Finset.univ.filter fun b : F =>
                  f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases b fun _ => c)
                      (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card) +
              (∑ c ∈ sliceSY f G x₀ w₀ vw, ∑ a ∈ sliceSX f G x₀ w₀ vw,
                (Finset.univ.filter fun b : F =>
                  f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
                    MvPolynomial.eval (Fin.cases a fun _ => b)
                      (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card) := by
              rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
          _ ≤ _ := Nat.add_le_add (Finset.sum_le_sum fun a _ => by
              calc _ ≤ ∑ c : F, (Finset.univ.filter fun b : F =>
                        f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
                          MvPolynomial.eval (Fin.cases b fun _ => c)
                            (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card :=
                      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                _ = _ := by
                    simp only [Finset.card_filter]
                    rw [← Fintype.sum_prod_type (fun p : F × F =>
                      if f (x₀ + a • w₀ + p.2 • vw.1 + p.1 • vw.2) ≠
                        MvPolynomial.eval (Fin.cases p.2 fun _ => p.1)
                          (planePoly f G d (x₀ + a • w₀) vw.1 vw.2) then 1 else 0)]
                    let e2 : F × F ≃ (Fin 2 → F) :=
                      { toFun := fun p => Fin.cases p.2 fun _ => p.1
                        invFun := fun z => (z 1, z 0)
                        left_inv := fun ⟨_, _⟩ => rfl
                        right_inv := fun z => by ext i; fin_cases i <;> rfl }
                    refine Fintype.sum_equiv e2 _ _ fun ⟨c, b⟩ => ?_
                    have hpt : x₀ + a • w₀ + b • vw.1 + c • vw.2 =
                        planeMap (x₀ + a • w₀) vw.1 vw.2 (Fin.cases b fun _ => c) := by
                      ext i
                      have h0 : (Fin.cases b (fun _ => c) : Fin 2 → F) 0 = b := rfl
                      have h1 : (Fin.cases b (fun _ => c) : Fin 2 → F) 1 = c := rfl
                      simp only [planeMap_apply, h0, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    dsimp only [e2, Equiv.coe_fn_mk, planeF_apply]; rw [hpt]
                    exact if_congr Iff.rfl rfl rfl)
              (Finset.sum_le_sum fun c _ => by
                calc _ ≤ ∑ a : F, (Finset.univ.filter fun b : F =>
                          f (x₀ + a • w₀ + b • vw.1 + c • vw.2) ≠
                            MvPolynomial.eval (Fin.cases a fun _ => b)
                              (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card :=
                        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  _ = _ := by
                      simp only [Finset.card_filter]
                      rw [← Fintype.sum_prod_type (fun p : F × F =>
                        if f (x₀ + p.1 • w₀ + p.2 • vw.1 + c • vw.2) ≠
                          MvPolynomial.eval (Fin.cases p.1 fun _ => p.2)
                            (planePoly f G d (x₀ + c • vw.2) w₀ vw.1) then 1 else 0)]
                      let e2 : F × F ≃ (Fin 2 → F) :=
                        { toFun := fun p => Fin.cases p.1 fun _ => p.2
                          invFun := fun z => (z 0, z 1)
                          left_inv := fun ⟨_, _⟩ => rfl
                          right_inv := fun z => by ext i; fin_cases i <;> rfl }
                      refine Fintype.sum_equiv e2 _ _ fun ⟨a, b⟩ => ?_
                      have hpt : x₀ + a • w₀ + b • vw.1 + c • vw.2 =
                          planeMap (x₀ + c • vw.2) w₀ vw.1 (Fin.cases a fun _ => b) := by
                        ext i
                        have h0 : (Fin.cases a (fun _ => b) : Fin 2 → F) 0 = a := rfl
                        have h1 : (Fin.cases a (fun _ => b) : Fin 2 → F) 1 = b := rfl
                        simp only [planeMap_apply, h0, h1, Pi.add_apply, Pi.smul_apply,
                          smul_eq_mul]; ring
                      dsimp only [e2, Equiv.coe_fn_mk, planeF_apply]; rw [hpt]
                      exact if_congr Iff.rfl rfl rfl)
      have hcast : ((q : ℝ) - (d : ℝ)) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ) ≤
          (∑ a ∈ sliceSX f G x₀ w₀ vw, ((Finset.univ.filter fun z : Fin 2 → F =>
            planeF f (x₀ + a • w₀) vw.1 vw.2 z ≠
              MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card : ℝ)) +
          (∑ c ∈ sliceSY f G x₀ w₀ vw, ((Finset.univ.filter fun z : Fin 2 → F =>
            planeF f (x₀ + c • vw.2) w₀ vw.1 z ≠
              MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)).card : ℝ)) := by
        have h1 : (((q - d) * (sliceB3D f G d x₀ w₀ vw).card : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : d ≤ q)] at h1; push_cast at h1; exact h1
      refine hcast.trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;>
        · rw [pointError_eq_card_div]; dsimp only [q]; rw [mul_div_cancel₀ _ (by positivity)]
    have hB_scale : (99 / 10 : ℝ) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ) / ((q : ℝ) * ((q : ℝ) -
      1)) ≤
        10 * ((∑ a ∈ sliceSX f G x₀ w₀ vw, pointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
            (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2))) / (q : ℝ) +
          (∑ c ∈ sliceSY f G x₀ w₀ vw, pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
            (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1))) /
            ((q : ℝ) - 1)) := by
      have hfac : (99 / 10 : ℝ) * (q : ℝ) ^ 2 ≤ 10 * ((q : ℝ) - (d : ℝ)) * ((q : ℝ) - 1) := by
        nlinarith
      have hsum_nn1 : 0 ≤ ∑ a ∈ sliceSX f G x₀ w₀ vw, pointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
          (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)) :=
        Finset.sum_nonneg fun _ _ => pointError_nonneg _ _
      have hsum_nn2 : 0 ≤ ∑ c ∈ sliceSY f G x₀ w₀ vw, pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
          (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)) :=
        Finset.sum_nonneg fun _ _ => pointError_nonneg _ _
      set S₁ := ∑ a ∈ sliceSX f G x₀ w₀ vw, pointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
          (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2))
      set S₂ := ∑ c ∈ sliceSY f G x₀ w₀ vw, pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
          (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1))
      have hle_sum : S₁ + S₂ ≤ (q : ℝ) * (S₁ / (q : ℝ) + S₂ / ((q : ℝ) - 1)) := by
        have ha : (q : ℝ) * (S₁ / (q : ℝ)) = S₁ := mul_div_cancel₀ _ hq_pos.ne'
        have hc : S₂ ≤ (q : ℝ) * (S₂ / ((q : ℝ) - 1)) := by
          rw [mul_div_assoc', le_div_iff₀ hq1_pos]; nlinarith
        linarith
      rw [div_le_iff₀ (mul_pos hq_pos hq1_pos)]
      have hstep : ((q : ℝ) - (d : ℝ)) * ((99 / 10 : ℝ) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ)) ≤
          ((q : ℝ) - (d : ℝ)) *
            (10 * (S₁ / (q : ℝ) + S₂ / ((q : ℝ) - 1)) * ((q : ℝ) * ((q : ℝ) - 1))) := by
        have hpos_q : 0 ≤ S₁ / (q : ℝ) + S₂ / ((q : ℝ) - 1) := by positivity
        calc _ = (99 / 10 : ℝ) * (((q : ℝ) - (d : ℝ)) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ)) := by
                ring
          _ ≤ (99 / 10 : ℝ) * ((q : ℝ) ^ 2 * (S₁ + S₂)) := by linarith
          _ ≤ (99 / 10 : ℝ) * ((q : ℝ) ^ 2 * ((q : ℝ) * (S₁ / (q : ℝ) + S₂ / ((q : ℝ) - 1)))) := by
              nlinarith
          _ = ((99 / 10 : ℝ) * (q : ℝ) ^ 2) * ((q : ℝ) * (S₁ / (q : ℝ) + S₂ / ((q : ℝ) - 1))) := by
              ring
          _ ≤ (10 * ((q : ℝ) - (d : ℝ)) * ((q : ℝ) - 1)) *
                ((q : ℝ) * (S₁ / (q : ℝ) + S₂ / ((q : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_right hfac (mul_nonneg hq_pos.le hpos_q)
          _ = _ := by ring
      exact le_of_mul_le_mul_left hstep hqd_pos
    have hver_sum :
        (((Finset.univ.filter fun a : F => ¬ GoodPlane f G (x₀ + a • w₀) vw.1 vw.2).card : ℝ) +
          10 * ∑ a ∈ sliceSX f G x₀ w₀ vw, pointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
            (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2))) ≤
        (21 / 2 : ℝ) * ∑ a : F,
          linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2) (planeG G (x₀ + a • w₀) vw.1 vw.2) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
      have h1 : (∑ a ∈ sliceSX f G x₀ w₀ vw, (10 : ℝ) * pointError (planeF f (x₀ +
        a • w₀) vw.1 vw.2)
          (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2))) =
          ∑ a : F, (10 : ℝ) * if GoodPlane f G (x₀ + a • w₀) vw.1 vw.2 then
            pointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
              (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)) else 0 := by
        unfold sliceSX; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have hdis := plane_disjoint_bound (f := f) hd hG hq (x₀ + a • w₀) vw.1 vw.2
      by_cases hg : GoodPlane f G (x₀ + a • w₀) vw.1 vw.2 <;> simp [hg] at hdis ⊢ <;> linarith
    have hhor_sum :
        (((Fstar.filter fun c : F => ¬ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1).card : ℝ) +
          10 * ∑ c ∈ sliceSY f G x₀ w₀ vw, pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
            (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1))) ≤
        (21 / 2 : ℝ) * ∑ c ∈ Fstar,
          linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1) (planeG G (x₀ + c • vw.2) w₀ vw.1) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
      have h1 : (∑ c ∈ sliceSY f G x₀ w₀ vw, (10 : ℝ) * pointError (planeF f (x₀ +
        c • vw.2) w₀ vw.1)
          (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1))) =
          ∑ c ∈ Fstar, (10 : ℝ) * if GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 then
            pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
              (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)) else 0 := by
        unfold sliceSY; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have hdis := plane_disjoint_bound (f := f) hd hG hq (x₀ + c • vw.2) w₀ vw.1
      by_cases hg : GoodPlane f G (x₀ + c • vw.2) w₀ vw.1 <;> simp [hg] at hdis ⊢ <;> linarith
    have hdiv1 := div_le_div_of_nonneg_right hver_sum hq_pos.le
    have hdiv2 := div_le_div_of_nonneg_right hhor_sum hq1_pos.le
    unfold sliceW
    set S₁ := ∑ a ∈ sliceSX f G x₀ w₀ vw, pointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
        (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + a • w₀) vw.1 vw.2))
    set S₂ := ∑ c ∈ sliceSY f G x₀ w₀ vw, pointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
        (fun z => MvPolynomial.eval z (planePoly f G d (x₀ + c • vw.2) w₀ vw.1))
    linarith [add_div ((Finset.univ.filter fun a : F =>
        ¬ GoodPlane f G (x₀ + a • w₀) vw.1 vw.2).card : ℝ) (10 * S₁) (q : ℝ),
      add_div ((Fstar.filter fun c : F =>
        ¬ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1).card : ℝ) (10 * S₂) ((q : ℝ) - 1),
      mul_div_assoc (10 : ℝ) S₁ (q : ℝ), mul_div_assoc (10 : ℝ) S₂ ((q : ℝ) - 1),
      mul_div_assoc (21 / 2 : ℝ) (∑ a : F, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
        (planeG G (x₀ + a • w₀) vw.1 vw.2)) (q : ℝ),
      mul_div_assoc (21 / 2 : ℝ) (∑ c ∈ Fstar, linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
        (planeG G (x₀ + c • vw.2) w₀ vw.1)) ((q : ℝ) - 1)]
  have hsum1 :
      (∑ vw ∈ indepCompletions n F w₀, (∑ a : F, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
        (planeG G (x₀ + a • w₀) vw.1 vw.2)) / (q : ℝ)) ≤
      (1012 / 100000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hq_pos]
    calc ∑ a : F, ∑ vw ∈ indepCompletions n F w₀, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
            (planeG G (x₀ + a • w₀) vw.1 vw.2)
        ≤ ∑ _a : F, (1012 / 100000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) :=
          Finset.sum_le_sum fun a _ => slice_vert_lpe_le hn hδ hq_big x₀ hw₀ a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsum2 :
      (∑ vw ∈ indepCompletions n F w₀, (∑ c ∈ Fstar,
        linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
          (planeG G (x₀ + c • vw.2) w₀ vw.1)) / ((q : ℝ) - 1)) ≤
      (101 / 10000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hq1_pos]
    calc ∑ c ∈ Fstar, ∑ vw ∈ indepCompletions n F w₀,
            linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1) (planeG G (x₀ + c • vw.2) w₀ vw.1)
        ≤ ∑ _c ∈ Fstar, (101 / 10000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) :=
          Finset.sum_le_sum fun c hc =>
            sum_indepCompletions_horiz_linePointError_le hn hδ hq_big x₀ hw₀
              (Finset.mem_erase.mp hc).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hFstar_r]; ring
  calc ∑ vw ∈ indepCompletions n F w₀, sliceW f G d x₀ w₀ vw
      ≤ ∑ vw ∈ indepCompletions n F w₀, (21 / 2 : ℝ) *
          ((∑ a : F, linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
            (planeG G (x₀ + a • w₀) vw.1 vw.2)) / (q : ℝ) +
          (∑ c ∈ Fstar, linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
            (planeG G (x₀ + c • vw.2) w₀ vw.1)) / ((q : ℝ) - 1)) :=
        Finset.sum_le_sum fun vw _ => hW_pt vw
    _ = (21 / 2 : ℝ) *
          ((∑ vw ∈ indepCompletions n F w₀, (∑ a : F,
            linePointError (planeF f (x₀ + a • w₀) vw.1 vw.2)
              (planeG G (x₀ + a • w₀) vw.1 vw.2)) / (q : ℝ)) +
          (∑ vw ∈ indepCompletions n F w₀, (∑ c ∈ Fstar,
            linePointError (planeF f (x₀ + c • vw.2) w₀ vw.1)
              (planeG G (x₀ + c • vw.2) w₀ vw.1)) / ((q : ℝ) - 1))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (215 / 1000 : ℝ) * ((indepCompletions n F w₀).card : ℝ) := by nlinarith

/-- Evaluating `U.map (Polynomial.evalRingHom a)` at `c` equals `U.evalEval a c`. -/
theorem eval_map_evalRingHom_slice {F : Type*} [Field F] (U : F[X][Y]) (a c : F) :
    (U.map (Polynomial.evalRingHom a)).eval c = U.evalEval a c := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.evalEval_add, hp, hq]
  | monomial m p =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom]
    simp [Polynomial.evalEval, Polynomial.eval_monomial]

/-- Subset Polishchuk–Spielman extraction on any 3-space `(v₁, v₂)` with `sliceW ≤ 47 / 100`. -/
theorem slicePS_extract {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    (x₀ w₀ : Fin n → F) (vw : (Fin n → F) × (Fin n → F)) (hW : sliceW f G d x₀ w₀ vw ≤ 47 / 100) :
    ∃ (U : F[X][Y]) (badRows : Finset F),
      U.natDegree ≤ d ∧ (∀ j, (U.coeff j).natDegree ≤ d) ∧
      badRows ⊆ sliceSY f G x₀ w₀ vw ∧ badRows.card ≤ 22 * Fintype.card F / 100 ∧
      (∀ c ∈ sliceSY f G x₀ w₀ vw, c ∉ badRows → ∀ a,
        U.evalEval a c = MvPolynomial.eval (Fin.cases a fun _ => 0)
          (planePoly f G d (x₀ + c • vw.2) w₀ vw.1)) ∧
      (((sliceSX f G x₀ w₀ vw).filter fun a =>
          U.evalEval a 0 ≠
            MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)).card : ℝ) ≤
        (155 / 1000 : ℝ) * (Fintype.card F : ℝ) ∧
      (529 / 1000 : ℝ) * (Fintype.card F : ℝ) ≤ ((sliceSY f G x₀ w₀ vw).card : ℝ) := by
  classical
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_r : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hd_r : 30000 * (d : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let Fstar : Finset F := Finset.univ.erase 0
  have hFstar_r : (Fstar.card : ℝ) = (q : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  let e : ℕ := 22 * q / 100
  have hW_terms :
      (((Finset.univ.filter fun a : F => ¬ GoodPlane f G (x₀ + a • w₀) vw.1 vw.2).card : ℝ) /
        (q : ℝ) ≤ 47 / 100) ∧
      (((Fstar.filter fun c : F => ¬ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1).card : ℝ) /
        ((q : ℝ) - 1) ≤ 47 / 100) ∧
      ((99 / 10 : ℝ) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        47 / 100) := by
    have h1 : 0 ≤ ((Finset.univ.filter fun a : F =>
        ¬ GoodPlane f G (x₀ + a • w₀) vw.1 vw.2).card : ℝ) / (q : ℝ) := by positivity
    have h2 : 0 ≤ ((Fstar.filter fun c : F =>
        ¬ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1).card : ℝ) / ((q : ℝ) - 1) := by positivity
    have h3 : 0 ≤ (99 / 10 : ℝ) * ((sliceB3D f G d x₀ w₀ vw).card : ℝ) /
        ((q : ℝ) * ((q : ℝ) - 1)) := by positivity
    unfold sliceW at hW
    exact ⟨by linarith, by linarith, by linarith⟩
  have hSX_r : (53 / 100 : ℝ) * (q : ℝ) ≤ ((sliceSX f G x₀ w₀ vw).card : ℝ) := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (fun a => GoodPlane f G (x₀ + a • w₀) vw.1 vw.2)
    rw [Finset.card_univ] at htot
    have hcast : ((sliceSX f G x₀ w₀ vw).card : ℝ) +
        ((Finset.univ.filter fun a : F => ¬ GoodPlane f G (x₀ + a • w₀) vw.1 vw.2).card : ℝ) =
        (q : ℝ) := by exact_mod_cast htot
    have hbad := (div_le_iff₀ hq_pos).mp hW_terms.1
    linarith
  have hSY_r : (529 / 1000 : ℝ) * (q : ℝ) ≤ ((sliceSY f G x₀ w₀ vw).card : ℝ) := by
    have htot := Finset.card_filter_add_card_filter_not (s := Fstar)
      (fun c => GoodPlane f G (x₀ + c • vw.2) w₀ vw.1)
    have hcast : ((sliceSY f G x₀ w₀ vw).card : ℝ) +
        ((Fstar.filter fun c : F => ¬ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1).card : ℝ) =
        (q : ℝ) - 1 := by
      have h1 : (((sliceSY f G x₀ w₀ vw).card +
          (Fstar.filter fun c : F => ¬ GoodPlane f G (x₀ + c • vw.2) w₀ vw.1).card : ℕ) : ℝ) =
          (Fstar.card : ℝ) := by exact_mod_cast htot
      push_cast at h1; linarith [hFstar_r]
    have hbad := (div_le_iff₀ hq1_pos).mp hW_terms.2.1
    linarith
  have hB_lt : (sliceB3D f G d x₀ w₀ vw).card < (e + 1) ^ 2 := by
    have hB_r : ((sliceB3D f G d x₀ w₀ vw).card : ℝ) ≤
      (47 / 990 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) := by
      have h1 := (div_le_iff₀ (mul_pos hq_pos hq1_pos)).mp hW_terms.2.2
      linarith
    have he_gt : (22 / 100 : ℝ) * (q : ℝ) < (e : ℝ) + 1 := by
      have : 22 * q < 100 * (e + 1) := by omega
      have hc : ((22 * q : ℕ) : ℝ) < ((100 * (e + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr this
      push_cast at hc; linarith
    have hsq : ((sliceB3D f G d x₀ w₀ vw).card : ℝ) < (((e + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hsq
  have he_le : (e : ℝ) ≤ (22 / 100 : ℝ) * (q : ℝ) := by
    have : 100 * e ≤ 22 * q := by omega
    have hc : ((100 * e : ℕ) : ℝ) ≤ ((22 * q : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at hc; linarith
  have hSX_nat : 2 * e + 2 * d < (sliceSX f G x₀ w₀ vw).card := by
    have hlt : ((2 * e + 2 * d : ℕ) : ℝ) < ((sliceSX f G x₀ w₀ vw).card : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hlt
  have hSY_nat : 2 * e + 2 * d < (sliceSY f G x₀ w₀ vw).card := by
    have hlt : ((2 * e + 2 * d : ℕ) : ℝ) < ((sliceSY f G x₀ w₀ vw).card : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hlt
  let Rrow (c : F) : Polynomial F :=
    (planePoly f G d (x₀ + c • vw.2) w₀ vw.1).restrictAffineLine 0 (Fin.cases 1 fun _ => 0)
  let Ccol (a : F) : Polynomial F :=
    (planePoly f G d (x₀ + a • w₀) vw.1 vw.2).restrictAffineLine 0 (Fin.cases 0 fun _ => 1)
  have hRrow_ev (c a : F) : (Rrow c).eval a =
      MvPolynomial.eval (Fin.cases a fun _ => 0) (planePoly f G d (x₀ + c • vw.2) w₀ vw.1) := by
    dsimp only [Rrow]; rw [MvPolynomial.eval_restrictAffineLine]
    refine congrArg (fun z => MvPolynomial.eval z _) ?_
    ext i; fin_cases i
    · change (0 : F) + a * 1 = a; ring
    · change (0 : F) + a * 0 = 0; ring
  have hCcol_ev (a c : F) : (Ccol a).eval c =
      MvPolynomial.eval (Fin.cases 0 fun _ => c) (planePoly f G d (x₀ + a • w₀) vw.1 vw.2) := by
    dsimp only [Ccol]; rw [MvPolynomial.eval_restrictAffineLine]
    refine congrArg (fun z => MvPolynomial.eval z _) ?_
    ext i; fin_cases i
    · change (0 : F) + c * 0 = 0; ring
    · change (0 : F) + c * 1 = c; ring
  obtain ⟨U, badRows, _, hUY, hUX, hbr_sub, hbr_card, _, _, hagreeR, _⟩ :=
    bivariate_polishchuk_spielman_subset (sliceSX f G x₀ w₀ vw) (sliceSY f G x₀ w₀ vw) Rrow Ccol
      (fun c hc => (MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans
        (planePoly_spec hd hG hq (Finset.mem_filter.mp hc).2).1)
      (fun a ha => (MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans
        (planePoly_spec hd hG hq (Finset.mem_filter.mp ha).2).1)
      (sliceB3D f G d x₀ w₀ vw)
      (fun a ha c hc hnot => by
        rw [hRrow_ev, hCcol_ev]
        by_contra hne
        exact hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha, hc⟩, ⟨0, fun h => hne h.symm⟩⟩))
      hB_lt hSX_nat hSY_nat
  let badA : Finset F := (sliceSX f G x₀ w₀ vw).filter fun a =>
    U.evalEval a 0 ≠ MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2)
  have hbadA_le : (badA.card : ℝ) ≤ (155 / 1000 : ℝ) * (q : ℝ) := by
    have hcol_hits (a : F) (ha : a ∈ badA) :
        ((sliceSY f G x₀ w₀ vw \ badRows).card - d) ≤
          ((sliceSY f G x₀ w₀ vw).filter fun c => (a, c) ∈ sliceB3D f G d x₀ w₀ vw).card := by
      have haS : a ∈ sliceSX f G x₀ w₀ vw := (Finset.mem_filter.mp ha).1
      have haNe : U.evalEval a 0 ≠ MvPolynomial.eval 0 (planePoly f G d (x₀ + a • w₀) vw.1 vw.2) :=
        (Finset.mem_filter.mp ha).2
      let pU : Polynomial F := U.map (Polynomial.evalRingHom a)
      have hpU_ev (c : F) : pU.eval c = U.evalEval a c := eval_map_evalRingHom_slice U a c
      have hp_ne : pU - Ccol a ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval 0) h0
        rw [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero, hpU_ev, hCcol_ev] at this
        have hz : (Fin.cases (0 : F) fun _ => (0 : F)) = (0 : Fin 2 → F) := by
          ext i; fin_cases i <;> rfl
        rw [hz] at this; exact haNe this
      have hroots : ((sliceSY f G x₀ w₀ vw \ badRows).filter fun c =>
          (a, c) ∉ sliceB3D f G d x₀ w₀ vw).card ≤ d := by
        refine (Polynomial.card_le_degree_of_subset_roots (p := pU - Ccol a) ?_).trans
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_map_le.trans hUY)
            ((MvPolynomial.natDegree_restrictAffineLine_le _ _ _).trans
              (planePoly_spec hd hG hq (Finset.mem_filter.mp haS).2).1)))
        intro c hc
        have hcm := Finset.mem_filter.mp hc
        have hcS : c ∈ sliceSY f G x₀ w₀ vw := (Finset.mem_sdiff.mp hcm.1).1
        have hcNotBr : c ∉ badRows := (Finset.mem_sdiff.mp hcm.1).2
        rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero,
          hpU_ev, hagreeR c hcS hcNotBr a, hRrow_ev, hCcol_ev]
        by_contra hne
        exact hcm.2 (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨haS, hcS⟩, ⟨0, fun h => hne h.symm⟩⟩)
      have htot := Finset.card_filter_add_card_filter_not (s := sliceSY f G x₀ w₀ vw \ badRows)
        (fun c => (a, c) ∈ sliceB3D f G d x₀ w₀ vw)
      have hsub : ((sliceSY f G x₀ w₀ vw \ badRows).filter fun c =>
            (a, c) ∈ sliceB3D f G d x₀ w₀ vw) ⊆
          (sliceSY f G x₀ w₀ vw).filter fun c => (a, c) ∈ sliceB3D f G d x₀ w₀ vw :=
        Finset.filter_subset_filter _ Finset.sdiff_subset
      have hle := Finset.card_le_card hsub
      omega
    have hsum_B :
        (∑ a ∈ badA, ((sliceSY f G x₀ w₀ vw).filter fun c =>
          (a, c) ∈ sliceB3D f G d x₀ w₀ vw).card) ≤ (sliceB3D f G d x₀ w₀ vw).card := by
      have hbij : (badA.sigma fun a => (sliceSY f G x₀ w₀ vw).filter fun c =>
            (a, c) ∈ sliceB3D f G d x₀ w₀ vw).card ≤ (sliceB3D f G d x₀ w₀ vw).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) (fun p hp => ?_)
          (fun a _ b _ heq => by
            cases a; cases b; simp only [Prod.mk.injEq] at heq
            cases heq.1; cases heq.2; rfl)
        exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      rwa [Finset.card_sigma] at hbij
    have hmul_nat : badA.card * ((sliceSY f G x₀ w₀ vw \ badRows).card - d) ≤
        (sliceB3D f G d x₀ w₀ vw).card := by
      calc badA.card * ((sliceSY f G x₀ w₀ vw \ badRows).card - d)
          = ∑ _a ∈ badA, ((sliceSY f G x₀ w₀ vw \ badRows).card - d) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ badA, ((sliceSY f G x₀ w₀ vw).filter fun c =>
              (a, c) ∈ sliceB3D f G d x₀ w₀ vw).card := Finset.sum_le_sum hcol_hits
        _ ≤ _ := hsum_B
    have hdiff_r : (308 / 1000 : ℝ) * (q : ℝ) ≤
        (((sliceSY f G x₀ w₀ vw \ badRows).card - d : ℕ) : ℝ) := by
      have hsdiff : (sliceSY f G x₀ w₀ vw \ badRows).card =
          (sliceSY f G x₀ w₀ vw).card - badRows.card := Finset.card_sdiff_of_subset hbr_sub
      have hbr_r : (badRows.card : ℝ) ≤ (22 / 100 : ℝ) * (q : ℝ) :=
        (Nat.cast_le.mpr hbr_card).trans he_le
      have hle : badRows.card ≤ (sliceSY f G x₀ w₀ vw).card := Finset.card_le_card hbr_sub
      have hsdiff_r : ((sliceSY f G x₀ w₀ vw \ badRows).card : ℝ) =
          ((sliceSY f G x₀ w₀ vw).card : ℝ) - (badRows.card : ℝ) := by
        rw [hsdiff, Nat.cast_sub hle]
      have hd_le_sdiff : d ≤ (sliceSY f G x₀ w₀ vw \ badRows).card := by
        exact_mod_cast (by linarith : (d : ℝ) ≤ ((sliceSY f G x₀ w₀ vw \ badRows).card : ℝ))
      rw [Nat.cast_sub hd_le_sdiff, hsdiff_r]; linarith
    have hB_r : ((sliceB3D f G d x₀ w₀ vw).card : ℝ) ≤
        (47 / 990 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) := by
      have h1 := (div_le_iff₀ (mul_pos hq_pos hq1_pos)).mp hW_terms.2.2
      linarith
    have hmul_r : (badA.card : ℝ) * (((sliceSY f G x₀ w₀ vw \ badRows).card - d : ℕ) : ℝ) ≤
        ((sliceB3D f G d x₀ w₀ vw).card : ℝ) := by exact_mod_cast hmul_nat
    nlinarith
  exact ⟨U, badRows, hUY, hUX, hbr_sub, hbr_card,
    fun c hc hnot a => (hagreeR c hc hnot a).trans (hRrow_ev c a), hbadA_le, hSY_r⟩

end Papers.arxiv_2403_02543
