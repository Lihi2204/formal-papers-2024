module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2411_08924.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Random Access Expectation Formulas, Average Sum Identity, and Erasure Gap

Expectation and coding-theoretic results for random access in projective geometry from Anina
Gruica, Maria Montanucci, and Ferdinando Zullo, *The Geometry of Codes for Random Access in DNA
Storage* (`arXiv:2411.08924v2`), proved under standard Lean axioms: stopping-time prefix events,
summability of `tailProb`/`tailProbSet`, Lemma 2.5 (`\label{lem:fi}`, `main.tex:295-300`),
Theorem 5.1 (`\label{thm:sumra}`, `main.tex:878-881`), code dimension $k$, minimum-distance
erasure recovery, and Lemma 5.2 (`\label{lem:delta}`, `main.tex:885-911`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08924

/-! ### Stopping-time prefixes, coupon-collector stage probabilities, and Lemma 2.5 -/

section TailAndHarmonic
variable {k n : ℕ} {F : Type*} [DivisionRing F]
/-- Event $\tau_P(\mathcal{G})(\omega) > t$ iff $P$ is not spanned by the first $t$ draws. -/
theorem coe_lt_stoppingTime_iff_notMem_range (G : Fin n → PG k F) (P : PG k F) (ω : ℕ → Fin n)
    (t : ℕ) : (t : ℕ∞) < stoppingTime G P ω ↔
      P ∉ projectiveSpan (Set.range (G ∘ fun r : Fin t ↦ ω r.val)) := by
  rw [coe_lt_stoppingTime_iff, recoversInDraws_def]
  suffices G '' (((Finset.range t).image ω : Finset (Fin n)) : Set (Fin n)) =
      Set.range (G ∘ fun r : Fin t ↦ ω r.val) by rw [this]
  ext Q; simp only [Finset.coe_image, Finset.coe_range, Set.image_image, Set.mem_image,
    Set.mem_Iio, Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨m, hm, hQ⟩ ↦ ⟨⟨m, hm⟩, hQ⟩, fun ⟨r, hQ⟩ ↦ ⟨r.val, r.is_lt, hQ⟩⟩
/-- For any extension `ext : (Fin t → Fin n) → (ℕ → Fin n)` preserving the first `t` draws,
`tailProb G P t` equals the uniform probability over `w : Fin t → Fin n` that
`stoppingTime G P (ext w) > t`. -/
theorem tailProb_eq_stoppingTime_prefix_prob (G : Fin n → PG k F) (P : PG k F) (t : ℕ)
    (ext : (Fin t → Fin n) → ℕ → Fin n) (hext : ∀ w (r : Fin t), ext w r.val = w r)
    [DecidablePred (fun w : Fin t → Fin n ↦ (t : ℕ∞) < stoppingTime G P (ext w))] :
    tailProb G P t =
      if n = 0 then 0
      else ((Finset.univ.filter
        (fun w : Fin t → Fin n ↦ (t : ℕ∞) < stoppingTime G P (ext w))).card : ℝ) /
        ((n : ℝ) ^ t) := by
  classical
  rw [tailProb_def]; split_ifs with hn
  · rfl
  · congr 2; refine Finset.card_bij (fun w _ ↦ w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ h)
      fun w hw ↦ ⟨w, ?_, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hsub : (fun r : Fin t ↦ ext w r.val) = w := funext (hext w)
      rw [coe_lt_stoppingTime_iff_notMem_range, hsub]; exact hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hsub : (fun r : Fin t ↦ ext w r.val) = w := funext (hext w)
      rw [coe_lt_stoppingTime_iff_notMem_range, hsub] at hw; exact hw
private noncomputable def finsetEnumEquiv {α : Type*} (S : Finset α) : Fin S.card ≃ S :=
  Fintype.equivOfCardEq (by simp)
private lemma range_finsetEnum {α : Type*} (S : Finset α) :
    Set.range (fun i : Fin S.card ↦ (finsetEnumEquiv S i).val) = (S : Set α) := by
  ext x; simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (finsetEnumEquiv S i).property,
    fun hx ↦ ⟨(finsetEnumEquiv S).symm ⟨x, hx⟩, by simp⟩⟩
private lemma image_univ_and_card_of_range [DecidableEq (PG k F)] {G : Fin n → PG k F}
    {S : Finset (PG k F)} (hG : Function.Injective G) (hS : Set.range G = (S : Set (PG k F))) :
    Finset.image G Finset.univ = S ∧ S.card = n := by
  have himg : Finset.image G Finset.univ = S :=
    Finset.coe_inj.mp (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hS])
  exact ⟨himg, by rw [← himg, Finset.card_image_of_injective _ hG, Finset.card_univ,
    Fintype.card_fin]⟩
/-- For an injective enumeration $\mathcal{G}$ of $S$, `tailProb` agrees with `tailProbSet`. -/
theorem tailProb_eq_tailProbSet {G : Fin n → PG k F} {S : Finset (PG k F)}
    (hG : Function.Injective G) (hS : Set.range G = (S : Set (PG k F))) (P : PG k F) (t : ℕ) :
    tailProb G P t = tailProbSet S P t := by
  classical
  rw [tailProb_def, tailProbSet_def, (image_univ_and_card_of_range hG hS).2]; split_ifs with hn
  · rfl
  let e : Fin n ≃ S := Equiv.ofBijective
    (fun i ↦ ⟨G i, Finset.mem_coe.mp (hS ▸ Set.mem_range_self i)⟩)
    ⟨fun _ _ h ↦ hG (congr_arg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      rcases hS ▸ Finset.mem_coe.mpr hy with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩
  congr 2; refine Finset.card_bij (fun w _ r ↦ e (w r))
    (fun w hw ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw)
    (fun _ _ _ _ hEq ↦ funext fun r ↦ e.injective (congr_fun hEq r)) fun u hu ↦
      ⟨fun r ↦ e.symm (u r), ?_, funext fun r ↦ e.apply_symm_apply (u r)⟩
  have hr : Set.range (G ∘ fun r ↦ e.symm (u r)) = Set.range (fun r ↦ (u r).val) := by
    ext Q; simp only [Set.mem_range, Function.comp_apply]; refine exists_congr fun r ↦ ?_
    change (e (e.symm (u r))).val = Q ↔ (u r).val = Q; rw [e.apply_symm_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rwa [hr]
/-- For an injective enumeration $\mathcal{G}$ of $S$, `randomAccessExpectation` agrees with
`randomAccessExpectationSet`. -/
theorem randomAccessExpectation_eq_randomAccessExpectationSet {G : Fin n → PG k F}
    {S : Finset (PG k F)} (hG : Function.Injective G) (hS : Set.range G = (S : Set (PG k F)))
    (P : PG k F) : randomAccessExpectation G P = randomAccessExpectationSet S P := by
  rw [randomAccessExpectation_def, randomAccessExpectationSet_def]
  exact tsum_congr (tailProb_eq_tailProbSet hG hS P)
private def wordImage {n t : ℕ} (w : Fin t → Fin n) : Finset (Fin n) := Finset.univ.image w
private def wordFiber {n : ℕ} (S : Finset (Fin n)) (t : ℕ) : Finset (Fin t → Fin n) :=
  Finset.univ.filter (fun w ↦ wordImage w = S)
private def stageCard (n s t : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin t → Fin n ↦ (wordImage w).card = s)).card
private noncomputable def stageProb (n s t : ℕ) : ℝ := (stageCard n s t : ℝ) / (n : ℝ) ^ t
private lemma card_wordFiber_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hcard : S₁.card = S₂.card)
    (t : ℕ) : (wordFiber S₁ t).card = (wordFiber S₂ t).card := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S₁ S₂ hcard
  have hσ_img : Finset.image σ S₁ = S₂ := by simpa [Finset.map_eq_image] using hσ
  have hcomp (τ : Equiv.Perm (Fin n)) (w : Fin t → Fin n) :
      wordImage (τ ∘ w) = Finset.image τ (wordImage w) := by
    simp [wordImage, Finset.image_image, Function.comp_def]
  refine Finset.card_bij (fun w _ r ↦ σ (w r)) (fun w hw ↦ by
      simp only [wordFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact (hcomp σ w).trans (hw.symm ▸ hσ_img))
    (fun _ _ _ _ hEq ↦ funext fun r ↦ σ.injective (congr_fun hEq r)) fun u hu ↦
      ⟨fun r ↦ σ.symm (u r), ?_, funext fun r ↦ σ.apply_symm_apply (u r)⟩
  simp only [wordFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  apply Finset.image_injective σ.injective; rw [← hcomp σ, hσ_img, ← hu]
  exact congr_arg wordImage (funext fun r ↦ σ.apply_symm_apply (u r))
private lemma sum_wordImage {n t : ℕ} (g : Finset (Fin n) → ℝ) :
    (∑ w : Fin t → Fin n, g (wordImage w)) = ∑ s ∈ Finset.range (n + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ((wordFiber S t).card : ℝ) * g S := by
  have hm1 : ∀ w ∈ (Finset.univ : Finset (Fin t → Fin n)),
      wordImage w ∈ (Finset.univ : Finset (Fin n)).powerset :=
    fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hm2 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset, S.card ∈ Finset.range (n + 1) :=
    fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S |>.trans (by simp)))
  have hf1 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∑ w ∈ (Finset.univ : Finset (Fin t → Fin n)) with wordImage w = S, g (wordImage w)) =
        ((wordFiber S t).card : ℝ) * g S := fun S _ ↦ by
    rw [Finset.sum_congr rfl fun _ hw ↦ by rw [(Finset.mem_filter.mp hw).2], Finset.sum_const,
      nsmul_eq_mul]; rfl
  rw [← Finset.sum_fiberwise_of_maps_to hm1, Finset.sum_congr rfl hf1,
    ← Finset.sum_fiberwise_of_maps_to hm2]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.powersetCard_eq_filter]
private lemma stageCard_eq_choose_mul_wordFiber {n s : ℕ} {S₀ : Finset (Fin n)}
    (hS₀ : S₀.card = s) (t : ℕ) : stageCard n s t = Nat.choose n s * (wordFiber S₀ t).card := by
  have h := sum_wordImage (t := t) (fun S : Finset (Fin n) ↦ if S.card = s then (1 : ℝ) else 0)
  have hL : (∑ w : Fin t → Fin n, if (wordImage w).card = s then (1 : ℝ) else 0) =
      (stageCard n s t : ℝ) := by rw [stageCard, Finset.card_filter, Nat.cast_sum]; simp
  have hmem : s ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hS₀ ▸ (Finset.card_le_univ S₀ |>.trans (by simp))))
  rw [hL, Finset.sum_eq_single s (fun m _ hms ↦ Finset.sum_eq_zero fun S hS ↦ by
    have hne : S.card ≠ s := fun hc ↦ hms ((Finset.mem_powersetCard.mp hS).2.symm.trans hc)
    rw [ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim, mul_zero]) (fun hn ↦ (hn hmem).elim)] at h
  have hc : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ((wordFiber S t).card : ℝ) * (if S.card = s then 1 else 0) = ((wordFiber S₀ t).card : ℝ) :=
    fun S hS ↦ by
      have hSc := (Finset.mem_powersetCard.mp hS).2
      rw [ite_eq_left_iff.mpr fun hne ↦ (hne hSc).elim, mul_one,
        Nat.cast_inj.mpr (card_wordFiber_eq (hSc.trans hS₀.symm) t)]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h; exact_mod_cast h
private lemma card_wordFiber_le_pow {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
    (wordFiber S t).card ≤ S.card ^ t := by
  have hsub : wordFiber S t ⊆ Finset.univ.filter (fun w : Fin t → Fin n ↦ ∀ r, w r ∈ S) := by
    intro w hw; simp only [wordFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact fun r ↦ hw ▸ Finset.mem_image_of_mem w (Finset.mem_univ r)
  have hbij : (Finset.univ.filter (fun w : Fin t → Fin n ↦ ∀ r, w r ∈ S)).card =
      (Finset.univ : Finset (Fin t → S)).card :=
    Finset.card_bij (fun w hw r ↦ ⟨w r, (Finset.mem_filter.mp hw).2 r⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hEq ↦ funext fun r ↦ congr_arg Subtype.val (congr_fun hEq r))
      (fun u _ ↦ ⟨fun r ↦ (u r).val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ (u r).property⟩, rfl⟩)
  exact (Finset.card_le_card hsub).trans
    (by rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin])
private lemma summable_stageProb {n s : ℕ} (hs : s < n) : Summable (stageProb n s) := by
  rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := s)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hs.le) with ⟨S₀, _, hS₀⟩
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le s).trans_lt hs
  refine Summable.of_nonneg_of_le
    (fun t ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hn_pos.le t)) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg (Nat.cast_nonneg s) hn_pos.le)
      ((div_lt_one hn_pos).mpr (by exact_mod_cast hs))).mul_left (Nat.choose n s : ℝ))
  rw [stageProb, stageCard_eq_choose_mul_wordFiber hS₀ t, div_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hn_pos.le t); push_cast
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast (hS₀ ▸ card_wordFiber_le_pow S₀ t)) (Nat.cast_nonneg _)
private lemma wordImage_snoc {n t : ℕ} (w : Fin t → Fin n) (x : Fin n) :
    wordImage (Fin.snoc w x) = insert x (wordImage w) := by
  ext y; simp only [wordImage, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) r,
    by rintro (rfl | ⟨j, rfl⟩); exacts [⟨Fin.last t, by simp⟩, ⟨j.castSucc, by simp⟩]⟩
private lemma stageCard_succ_succ (n s t : ℕ) : stageCard n (s + 1) (t + 1) =
    (s + 1) * stageCard n (s + 1) t + (n - s) * stageCard n s t := by
  simp only [stageCard, Finset.card_filter]
  rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, wordImage_snoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [← Finset.sum_add_sum_compl (wordImage w)]
  have hm : ∀ x ∈ wordImage w, (if (insert x (wordImage w)).card = s + 1 then 1 else 0) =
      if (wordImage w).card = s + 1 then 1 else 0 := fun _ hx ↦ by rw [Finset.insert_eq_of_mem hx]
  have hn : ∀ x ∈ (wordImage w)ᶜ, (if (insert x (wordImage w)).card = s + 1 then 1 else 0) =
      if (wordImage w).card = s then 1 else 0 := fun _ hx ↦ by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)]; simp
  congr 1
  · rw [Finset.sum_congr rfl hm, Finset.sum_const, smul_eq_mul]; split_ifs with hc <;> simp [hc]
  · rw [Finset.sum_congr rfl hn, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
      smul_eq_mul]; split_ifs with hc <;> simp [hc]
private lemma tsum_stageProb_eq {n s : ℕ} (hs : s < n) :
    (∑' t : ℕ, stageProb n s t) = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
  induction s with
  | zero =>
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hfun : stageProb n 0 = fun t : ℕ ↦ if t = 0 then (1 : ℝ) else 0 := by
      ext (_ | t)
      · rw [stageProb, stageCard, Finset.filter_true_of_mem fun _ _ ↦ by simp [wordImage]]; simp
      · have h0 : stageCard n 0 (t + 1) = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ Finset.notMem_empty (w 0)
            (Finset.card_eq_zero.mp hw ▸ Finset.mem_image_of_mem w (Finset.mem_univ 0)))
        simp [stageProb, h0]
    rw [hfun, tsum_ite_eq, Nat.sub_zero, div_self hn_ne]
  | succ s ih =>
    have hs_lt : s < n := Nat.lt_of_succ_lt hs
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_le s).trans_lt hs_lt |>.ne'
    have hsum1 := summable_stageProb hs
    have hstep (t : ℕ) : stageProb n (s + 1) (t + 1) =
        (((s + 1 : ℕ) : ℝ) / (n : ℝ)) * stageProb n (s + 1) t +
          (((n - s : ℕ) : ℝ) / (n : ℝ)) * stageProb n s t := by
      simp only [stageProb, stageCard_succ_succ, pow_succ', Nat.cast_add, Nat.cast_mul]; ring
    have hhas := (hasSum_nat_add_iff' 1).mpr hsum1.hasSum
    simp only [Finset.sum_range_one] at hhas
    have hshift : (∑' t : ℕ, stageProb n (s + 1) t) = ∑' t : ℕ, stageProb n (s + 1) (t + 1) := by
      linarith [hhas.tsum_eq,
        show stageProb n (s + 1) 0 = 0 by simp [stageProb, stageCard, wordImage]]
    rw [tsum_congr hstep, Summable.tsum_add (hsum1.mul_left _)
      ((summable_stageProb hs_lt).mul_left _), tsum_mul_left, tsum_mul_left, ih hs_lt] at hshift
    have hsub_ne : ((n - s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hs_lt).ne'
    have hsub1_ne : ((n - (s + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hs).ne'
    rw [show (((n - s : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n - s : ℕ) : ℝ)) = 1 by
      field_simp] at hshift
    have hmul := congr_arg ((n : ℝ) * ·) hshift
    exact eq_div_of_mul_eq hsub1_ne (by
      rw [Nat.cast_sub hs.le]; linarith [show (n : ℝ) * ((((s + 1 : ℕ) : ℝ) / (n : ℝ)) *
          (∑' t : ℕ, stageProb n (s + 1) t) + 1) =
            ((s + 1 : ℕ) : ℝ) * (∑' t : ℕ, stageProb n (s + 1) t) + (n : ℝ) by field_simp])
private lemma n_ne_zero_of_mem_span_range {G : Fin n → PG k F} {P : PG k F}
    (hP : P ∈ projectiveSpan (Set.range G)) : n ≠ 0 := by
  rintro rfl; rw [show Set.range G = ∅ by ext x; simp, projectiveSpan_empty] at hP; exact hP
private lemma tailProb_eq_sum_stageProb {G : Fin n → PG k F} {P : PG k F}
    (hP : P ∈ projectiveSpan (Set.range G)) (t : ℕ) : tailProb G P t = ∑ s ∈ Finset.range n,
      (((Nat.choose n s - alpha G P s : ℕ) : ℝ) / (Nat.choose n s : ℝ)) * stageProb n s t := by
  classical
  have hn : n ≠ 0 := n_ne_zero_of_mem_span_range hP
  rw [tailProb_def, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
  let g (S : Finset (Fin n)) : ℝ := if P ∉ projectiveSpan (G '' (S : Set (Fin n))) then 1 else 0
  have hcard : ((Finset.univ.filter
      (fun w : Fin t → Fin n ↦ P ∉ projectiveSpan (Set.range (G ∘ w)))).card : ℝ) =
        ∑ w : Fin t → Fin n, g (wordImage w) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hr : Set.range (G ∘ w) = G '' (wordImage w : Set (Fin n)) := by
      ext Q; simp [wordImage, Set.mem_range, Set.mem_image]
    dsimp [g]; rw [hr]; split_ifs <;> simp
  have htop : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard n,
      ((wordFiber S t).card : ℝ) * g S) = 0 := Finset.sum_eq_zero fun S hS ↦ by
    have huniv : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
      (by rw [Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2])
    have hp : P ∈ projectiveSpan (G '' (S : Set (Fin n))) := by simpa [huniv] using hP
    dsimp [g]; rw [ite_eq_right_iff.mpr fun hc ↦ (hc hp).elim, mul_zero]
  rw [hcard, sum_wordImage, Finset.sum_range_succ, htop, add_zero, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
  have hc_ne : (Nat.choose n s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs.le).ne'
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ((wordFiber S t).card : ℝ) * g S =
        ((stageCard n s t : ℝ) / (Nat.choose n s : ℝ)) * g S := fun S hS ↦ by
    rw [stageCard_eq_choose_mul_wordFiber (Finset.mem_powersetCard.mp hS).2 t, Nat.cast_mul,
      mul_div_cancel_left₀ _ hc_ne]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).powersetCard s)
    (fun S : Finset (Fin n) ↦ P ∈ projectiveSpan (G '' (S : Set (Fin n))))
  rw [← alpha_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at htot
  have hg_sum : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, g S) =
      ((Nat.choose n s - alpha G P s : ℕ) : ℝ) := by
    rw [← show (((Finset.univ : Finset (Fin n)).powersetCard s).filter
        (fun S : Finset (Fin n) ↦ P ∉ projectiveSpan (G '' (S : Set (Fin n))))).card =
          Nat.choose n s - alpha G P s by omega, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [g]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hg_sum, stageProb, div_eq_mul_inv]; ring
/-- Whenever $P \in \langle \mathcal{G} \rangle$, `tailProb G P` is summable. -/
theorem summable_tailProb {G : Fin n → PG k F} {P : PG k F}
    (hP : P ∈ projectiveSpan (Set.range G)) : Summable (tailProb G P) :=
  (funext (tailProb_eq_sum_stageProb hP)) ▸
    summable_sum fun _ hs ↦ (summable_stageProb (Finset.mem_range.mp hs)).mul_left _
/-- For any $\mathcal{G}$ of full projective rank $k$, `tailProb G P` is summable. -/
theorem summable_tailProb_of_hasFullProjectiveRank {G : Fin n → PG k F}
    (hG : HasFullProjectiveRank G) (P : PG k F) : Summable (tailProb G P) :=
  summable_tailProb (by rw [(hasFullProjectiveRank_def G).mp hG]; exact Set.mem_univ P)
/-- Whenever $P \in \langle \mathcal{G} \rangle$, `tailProbSet G P` is summable. -/
theorem summable_tailProbSet {G : Finset (PG k F)} {P : PG k F}
    (hP : P ∈ projectiveSpan (G : Set (PG k F))) : Summable (tailProbSet G P) := by
  have hInj : Function.Injective (fun i : Fin G.card ↦ (finsetEnumEquiv G i).val) :=
    Subtype.val_injective.comp (finsetEnumEquiv G).injective
  rw [← funext (tailProb_eq_tailProbSet hInj (range_finsetEnum G) P)]
  exact summable_tailProb ((range_finsetEnum G).symm ▸ hP)
/-- For any finite point set $\mathcal{G}$ of full rank $k$, `tailProbSet G P` is summable. -/
theorem summable_tailProbSet_of_hasFullProjectiveRank {G : Finset (PG k F)}
    (hG : HasFullProjectiveRankSet G) (P : PG k F) : Summable (tailProbSet G P) :=
  summable_tailProbSet (by rw [(hasFullProjectiveRankSet_def G).mp hG]; exact Set.mem_univ P)
/-- Coupon-collector stage decomposition of `randomAccessExpectation`. -/
theorem randomAccessExpectation_eq_stageSum {G : Fin n → PG k F} {P : PG k F}
    (hP : P ∈ projectiveSpan (Set.range G)) : randomAccessExpectation G P = ∑ s ∈ Finset.range n,
      (((Nat.choose n s - alpha G P s : ℕ) : ℝ) / (Nat.choose n s : ℝ)) *
        ((n : ℝ) / ((n - s : ℕ) : ℝ)) := by
  rw [randomAccessExpectation_def, tsum_congr (tailProb_eq_sum_stageProb hP),
    Summable.tsum_finsetSum fun s hs ↦ (summable_stageProb (Finset.mem_range.mp hs)).mul_left _]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [tsum_mul_left, tsum_stageProb_eq (Finset.mem_range.mp hs)]
private lemma harmonic_real_eq_sum_range (m : ℕ) :
    ((harmonic m : ℚ) : ℝ) = ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih => rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]; push_cast; rfl
/-- Harmonic-binomial expectation identity for any $P \in \langle \mathcal{G} \rangle$. -/
theorem randomAccessExpectation_eq_harmonic_sub_sum_of_mem_span {G : Fin n → PG k F} {P : PG k F}
    (hP : P ∈ projectiveSpan (Set.range G)) : randomAccessExpectation G P =
      (n : ℝ) * (harmonic n : ℝ) -
        ∑ s ∈ Finset.Ico 1 n, (alpha G P s : ℝ) / (Nat.choose (n - 1) s : ℝ) := by
  have hn_ne0 : n ≠ 0 := n_ne_zero_of_mem_span_range hP
  have hsplit : ∀ s ∈ Finset.range n,
      (((Nat.choose n s - alpha G P s : ℕ) : ℝ) / (Nat.choose n s : ℝ)) *
          ((n : ℝ) / ((n - s : ℕ) : ℝ)) = (n : ℝ) * (((n - s : ℕ) : ℝ))⁻¹ -
            ((alpha G P s : ℝ) / (Nat.choose n s : ℝ)) * ((n : ℝ) / ((n - s : ℕ) : ℝ)) :=
    fun s hs ↦ by
      have hc : (Nat.choose n s : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Finset.mem_range.mp hs).le).ne'
      rw [Nat.cast_sub (alpha_le_choose G P s), sub_div, sub_mul, div_self hc, one_mul,
        div_eq_mul_inv]
  rw [randomAccessExpectation_eq_stageSum hP, Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
    ← Finset.mul_sum]; congr 1
  · congr 1; rw [harmonic_real_eq_sum_range, ← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [show n - (n - 1 - s) = s + 1 by have := Finset.mem_range.mp hs; omega]
  · rw [← Finset.sum_subset (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Ico] at hs
      have habs : (Nat.choose (n - 1) s : ℝ) * (n : ℝ) =
          (Nat.choose n s : ℝ) * ((n - s : ℕ) : ℝ) := by
        have hnat := Nat.choose_mul_succ_eq (n - 1) s
        rw [show n - 1 + 1 = n by omega] at hnat; exact_mod_cast hnat
      have hsub_ne : ((n - s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - s ≠ 0 by omega)
      have hc0 : (Nat.choose n s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs.2.le).ne'
      have hc1 : (Nat.choose (n - 1) s : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : s ≤ n - 1)).ne'
      field_simp; nlinarith
    · intro s hs hnot
      obtain rfl : s = 0 := by have := Finset.mem_range.mp hs; rw [Finset.mem_Ico] at hnot; omega
      simp [alpha_zero]
/-- Harmonic-binomial expectation identity for any $\mathcal{G}$ of full projective rank $k$. -/
theorem randomAccessExpectation_eq_harmonic_sub_sum {G : Fin n → PG k F}
    (hG : HasFullProjectiveRank G) (P : PG k F) : randomAccessExpectation G P =
      (n : ℝ) * (harmonic n : ℝ) -
        ∑ s ∈ Finset.Ico 1 n, (alpha G P s : ℝ) / (Nat.choose (n - 1) s : ℝ) :=
  randomAccessExpectation_eq_harmonic_sub_sum_of_mem_span
    (by rw [(hasFullProjectiveRank_def G).mp hG]; exact Set.mem_univ P)
/-- Finite-set harmonic-binomial expectation identity for $P \in \langle \mathcal{G} \rangle$. -/
theorem randomAccessExpectationSet_eq_harmonic_sub_sum_of_mem_span {G : Finset (PG k F)}
    {P : PG k F} (hP : P ∈ projectiveSpan (G : Set (PG k F))) : randomAccessExpectationSet G P =
      (G.card : ℝ) * (harmonic G.card : ℝ) -
        ∑ s ∈ Finset.Ico 1 G.card, (alphaSet G P s : ℝ) / (Nat.choose (G.card - 1) s : ℝ) := by
  classical
  let e := finsetEnumEquiv G; let enumG : Fin G.card → PG k F := fun i ↦ (e i).val
  have hInj := Subtype.val_injective.comp e.injective; have hRange := range_finsetEnum G
  rw [← randomAccessExpectation_eq_randomAccessExpectationSet hInj hRange P,
    randomAccessExpectation_eq_harmonic_sub_sum_of_mem_span (hRange.symm ▸ hP)]
  exact congr_arg _ (Finset.sum_congr rfl fun s _ ↦ by
    rw [alpha_eq_alphaSet hInj (image_univ_and_card_of_range hInj hRange).1 P s])
/-- Finite-set harmonic-binomial expectation identity for full-rank $\mathcal{G}$. -/
theorem randomAccessExpectationSet_eq_harmonic_sub_sum {G : Finset (PG k F)}
    (hG : HasFullProjectiveRankSet G) (P : PG k F) : randomAccessExpectationSet G P =
      (G.card : ℝ) * (harmonic G.card : ℝ) -
        ∑ s ∈ Finset.Ico 1 G.card, (alphaSet G P s : ℝ) / (Nat.choose (G.card - 1) s : ℝ) :=
  randomAccessExpectationSet_eq_harmonic_sub_sum_of_mem_span
    (by rw [(hasFullProjectiveRankSet_def G).mp hG]; exact Set.mem_univ P)
end TailAndHarmonic
/-! ### Average expectation identity (Theorem 5.1) and minimum-distance gap (Lemma 5.2) -/
section FieldResults
variable {k n : ℕ} {F : Type*} [Field F]
private def wordSpan {t : ℕ} (G : Fin n → PG k F) (w : Fin t → Fin n) :
    Submodule F (Fin k → F) := ⨆ r : Fin t, (G (w r)).submodule
private lemma finrank_wordSpan_snoc {t : ℕ} (G : Fin n → PG k F) (w : Fin t → Fin n) (i : Fin n)
    [Decidable (G i ∈ projectiveSpan (Set.range (G ∘ w)))] :
    Module.finrank F (wordSpan G (Fin.snoc w i)) = Module.finrank F (wordSpan G w) +
      if G i ∈ projectiveSpan (Set.range (G ∘ w)) then 0 else 1 := by
  let w' : Fin (t + 1) → Fin n := Fin.snoc w i
  have hsup : wordSpan G w' = wordSpan G w ⊔ (G i).submodule := le_antisymm
    (iSup_le fun r ↦ Fin.lastCases (by simp [w', le_sup_right]) (fun j ↦ by
      simp only [w', Fin.snoc_castSucc]
      exact le_sup_of_le_left (le_iSup (fun j : Fin t ↦ (G (w j)).submodule) j)) r)
    (sup_le (iSup_le fun j ↦ (show w' j.castSucc = w j by simp [w']) ▸
        le_iSup (fun r : Fin (t + 1) ↦ (G (w' r)).submodule) j.castSucc)
      ((show w' (Fin.last t) = i by simp [w']) ▸
        le_iSup (fun r : Fin (t + 1) ↦ (G (w' r)).submodule) (Fin.last t)))
  have hmem : G i ∈ projectiveSpan (Set.range (G ∘ w)) ↔ (G i).submodule ≤ wordSpan G w := by
    rw [mem_projectiveSpan_iff, iSup_range]; rfl
  change Module.finrank F (wordSpan G w') = _; rw [hsup]; split_ifs with h
  · rw [sup_eq_left.mpr (hmem.mp h), add_zero]
  · have hP : Module.finrank F (G i).submodule = 1 := Projectivization.finrank_submodule (G i)
    have hrel := Submodule.finrank_sup_add_finrank_inf_eq (wordSpan G w) (G i).submodule
    have hle : Module.finrank F ↥(wordSpan G w ⊓ (G i).submodule) ≤ 1 :=
      hP ▸ Submodule.finrank_mono inf_le_right
    have hne : Module.finrank F ↥(wordSpan G w ⊓ (G i).submodule) ≠ 1 := fun h1 ↦
      (h ∘ hmem.mpr) (le_inf_iff.mp
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hP.symm)).ge).1
    omega
/-- Average identity $\sum_{i=1}^n \mathbb{E}[\tau_{P_i}(\mathcal{G})] = k n$. -/
theorem sum_randomAccessExpectation_eq (G : Fin n → PG k F) (hG : HasFullProjectiveRank G) :
    ∑ i : Fin n, randomAccessExpectation G (G i) = (k : ℝ) * (n : ℝ) := by
  classical
  by_cases hn : n = 0
  · subst hn; simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); have hn_ne := hn_pos.ne'
  let avgDim (t : ℕ) : ℝ :=
    (∑ w : Fin t → Fin n, (Module.finrank F (wordSpan G w) : ℝ)) / (n : ℝ) ^ t
  have havg0 : avgDim 0 = 0 := by
    simp [avgDim, fun w : Fin 0 → Fin n ↦ show wordSpan G w = ⊥ by simp [wordSpan]]
  have hstep (t : ℕ) : avgDim (t + 1) - avgDim t =
      ((n : ℝ))⁻¹ * ∑ i : Fin n, tailProb G (G i) t := by
    have hsum : (∑ w' : Fin (t + 1) → Fin n, (Module.finrank F (wordSpan G w') : ℝ)) =
        (n : ℝ) * (∑ w : Fin t → Fin n, (Module.finrank F (wordSpan G w) : ℝ)) +
          ∑ i : Fin n, (((Finset.univ.filter
            (fun w : Fin t → Fin n ↦ G i ∉ projectiveSpan (Set.range (G ∘ w)))).card : ℝ)) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
      change (∑ i : Fin n, ∑ w : Fin t → Fin n,
        (Module.finrank F (wordSpan G (Fin.snoc w i)) : ℝ)) = _
      simp only [finrank_wordSpan_snoc, Nat.cast_add, Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    simp only [avgDim, hsum, pow_succ', tailProb_def, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; field_simp; ring
  have htend1 : Filter.Tendsto avgDim Filter.atTop
      (nhds (((n : ℝ))⁻¹ * ∑ i : Fin n, randomAccessExpectation G (G i))) := by
    have htel (T : ℕ) : avgDim T =
        ((n : ℝ))⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin n, tailProb G (G i) t := by
      simpa [havg0, Finset.sum_congr rfl fun t _ ↦ hstep t, ← Finset.mul_sum] using
        (Finset.sum_range_sub avgDim T).symm
    rw [funext htel]; refine Filter.Tendsto.const_mul _ (HasSum.tendsto_sum_nat ?_)
    simpa only [randomAccessExpectation_def] using
      hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
        (summable_tailProb_of_hasFullProjectiveRank hG (G i)).hasSum
  have hub (T : ℕ) : avgDim T ≤ (k : ℝ) := by
    have hle : ∀ w ∈ (Finset.univ : Finset (Fin T → Fin n)),
        (Module.finrank F (wordSpan G w) : ℝ) ≤ (k : ℝ) := fun w _ ↦ by
      exact_mod_cast (Submodule.finrank_le (wordSpan G w)).trans
        (by rw [Module.finrank_pi, Fintype.card_fin])
    refine (div_le_iff₀ (pow_pos hn_pos T)).mpr ((Finset.sum_le_sum hle).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_comm]
  have hlb (T : ℕ) : (k : ℝ) - (k : ℝ) * ∑ j : Fin n, tailProb G (G j) T ≤ avgDim T := by
    have hpt (w : Fin T → Fin n) : (k : ℝ) - (Module.finrank F (wordSpan G w) : ℝ) ≤
        (k : ℝ) * ∑ j : Fin n,
          if G j ∉ projectiveSpan (Set.range (G ∘ w)) then (1 : ℝ) else 0 := by
      by_cases hall : ∀ j : Fin n, G j ∈ projectiveSpan (Set.range (G ∘ w))
      · have htop : wordSpan G w = ⊤ := top_unique <| by
          rw [← hasFullProjectiveRank_iff_iSup_eq_top.mp hG]; exact iSup_le fun j ↦ by
            have hj := hall j; rw [mem_projectiveSpan_iff, iSup_range] at hj; exact hj
        rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin, sub_self]
        exact mul_nonneg k.cast_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      · push Not at hall; rcases hall with ⟨j₀, hj₀⟩
        let ind (j : Fin n) : ℝ := if G j ∉ projectiveSpan (Set.range (G ∘ w)) then 1 else 0
        have h1 : (1 : ℝ) ≤ ∑ j : Fin n, ind j :=
          (ite_eq_left_iff.mpr fun hc ↦ (hc hj₀).elim : ind j₀ = 1).symm.le.trans
            (Finset.single_le_sum (f := ind) (fun _ _ ↦ by dsimp [ind]; split_ifs <;> norm_num)
              (Finset.mem_univ j₀))
        nlinarith [Nat.cast_nonneg (α := ℝ) k,
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ (Module.finrank F (wordSpan G w) : ℝ))]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T → Fin n))) fun w _ ↦ hpt w
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum,
      Finset.sum_comm, show (∑ j : Fin n, ∑ w : Fin T → Fin n,
        if G j ∉ projectiveSpan (Set.range (G ∘ w)) then (1 : ℝ) else 0) =
          ((n : ℝ) ^ T) * ∑ j : Fin n, tailProb G (G j) T by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [tailProb_def, ite_eq_right_iff.mpr fun h ↦ (hn h).elim, Finset.card_filter,
          Nat.cast_sum]; rw [mul_div_cancel₀ _ (pow_ne_zero T hn_ne)]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp] at hsum
    refine (le_div_iff₀ (pow_pos hn_pos T)).mpr (by linarith [hsum,
      show ((k : ℝ) - (k : ℝ) * ∑ j, tailProb G (G j) T) * (n : ℝ) ^ T =
        (n : ℝ) ^ T * (k : ℝ) - (k : ℝ) * ((n : ℝ) ^ T * ∑ j, tailProb G (G j) T) by ring])
  have htend_low : Filter.Tendsto
      (fun T ↦ (k : ℝ) - (k : ℝ) * ∑ j : Fin n, tailProb G (G j) T) Filter.atTop
        (nhds (k : ℝ)) := by
    simpa using tendsto_const_nhds.sub (Filter.Tendsto.const_mul (k : ℝ)
      (summable_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
        summable_tailProb_of_hasFullProjectiveRank hG (G j)).tendsto_atTop_zero)
  have hEq := tendsto_nhds_unique htend1
    (tendsto_of_tendsto_of_tendsto_of_le_of_le htend_low tendsto_const_nhds hlb hub)
  exact (inv_mul_eq_iff_eq_mul₀ hn_ne).mp hEq |>.trans (mul_comm _ _)
/-- Sum identity $\sum_{P \in \mathcal{G}} \mathbb{E}[\tau_P(\mathcal{G})] = k |\mathcal{G}|$. -/
theorem sum_randomAccessExpectationSet_eq (G : Finset (PG k F))
    (hG : HasFullProjectiveRankSet G) :
    ∑ P ∈ G, randomAccessExpectationSet G P = (k : ℝ) * (G.card : ℝ) := by
  let e := finsetEnumEquiv G; let enumG : Fin G.card → PG k F := fun i ↦ (e i).val
  have hInj := Subtype.val_injective.comp e.injective; have hRange := range_finsetEnum G
  rw [← Finset.sum_coe_sort G (fun P ↦ randomAccessExpectationSet G P),
    ← e.sum_comp (fun x : G ↦ randomAccessExpectationSet G x.val), Finset.sum_congr rfl fun i _ ↦
      (randomAccessExpectation_eq_randomAccessExpectationSet hInj hRange (enumG i)).symm]
  exact sum_randomAccessExpectation_eq enumG
    (by rw [hasFullProjectiveRank_def, hRange, ← hasFullProjectiveRankSet_def]; exact hG)
private lemma vecMulLinear_generatorMatrixOfPoints_injective {G : Fin n → PG k F}
    (hG : HasFullProjectiveRank G) :
    Function.Injective (generatorMatrixOfPoints G).vecMulLinear := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro a ha; rw [LinearMap.mem_ker] at ha
  let φ : (Fin k → F) →ₗ[F] F := ∑ i : Fin k, a i • LinearMap.proj i
  have hφ_apply (v : Fin k → F) : φ v = ∑ i : Fin k, a i * v i := by simp [φ, smul_eq_mul]
  have hker : (⨆ j : Fin n, (G j).submodule) ≤ LinearMap.ker φ := iSup_le fun j ↦ by
    rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      hφ_apply]; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using congr_fun ha j
  rw [hasFullProjectiveRank_iff_iSup_eq_top.mp hG] at hker; ext i
  have hi : Pi.single i (1 : F) ∈ LinearMap.ker φ := hker Submodule.mem_top
  rw [LinearMap.mem_ker, hφ_apply] at hi; simpa [Pi.single_apply] using hi
/-- If $\mathcal{G}$ has full projective rank $k$, `codeOfPoints G` has dimension $k$. -/
theorem finrank_codeOfPoints_eq {G : Fin n → PG k F} (hG : HasFullProjectiveRank G) :
    Module.finrank F (codeOfPoints G) = k := by
  rw [codeOfPoints_def, Matrix.generatedBy_def,
    LinearMap.finrank_range_of_inj (vecMulLinear_generatorMatrixOfPoints_injective hG),
    Module.finrank_pi, Fintype.card_fin]
/-- Choosing non-zero representative columns for $\mathcal{G}$ preserves `Set.hammingMinDist`. -/
theorem hammingMinDist_generatedBy_eq_codeOfPoints [DecidableEq F] (G : Fin n → PG k F)
    (M : Matrix (Fin k) (Fin n) F) (hM : ∀ j : Fin n, ∃ hne : (fun i ↦ M i j) ≠ 0,
      Projectivization.mk F (fun i ↦ M i j) hne = G j) :
    Set.hammingMinDist (M.generatedBy : Set (Fin n → F)) =
      Set.hammingMinDist (codeOfPoints G : Set (Fin n → F)) := by
  have hu : ∀ j : Fin n, ∃ u : Fˣ, ∀ i : Fin k, M i j = (u : F) * (G j).rep i := fun j ↦ by
    rcases hM j with ⟨_, hj⟩; rw [← (G j).mk_rep, Projectivization.mk_eq_mk_iff] at hj
    exact hj.imp fun u hu i ↦ by simpa [Units.smul_def, smul_eq_mul] using (congr_fun hu i).symm
  choose u hu using hu; let scale : (Fin n → F) → (Fin n → F) := fun c j ↦ (u j : F) * c j
  have himg : (M.generatedBy : Set _) = scale '' (codeOfPoints G : Set (Fin n → F)) := by
    ext c; simp only [SetLike.mem_coe, Matrix.mem_generatedBy_iff, mem_codeOfPoints_iff,
      Set.mem_image]
    refine ⟨fun ⟨a, hc⟩ ↦ ⟨fun j ↦ ∑ i, a i * (G j).rep i, ⟨a, rfl⟩, hc ▸ funext fun j ↦ ?_⟩,
      fun ⟨_, ⟨a, rfl⟩, hc⟩ ↦ ⟨a, hc ▸ funext fun j ↦ ?_⟩⟩ <;>
      · simp only [scale, Matrix.vecMul, dotProduct, hu j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [himg]; exact Set.hammingMinDist_image scale fun _ _ _ _ _ ↦ by
    simp only [hammingDist, scale, ne_eq, mul_right_inj' (u _).ne_zero]
/-- Reordering the points of $\mathcal{G}$ along a bijection preserves `Set.hammingMinDist`. -/
theorem hammingMinDist_codeOfPoints_comp_equiv [DecidableEq F] {m : ℕ} (G : Fin n → PG k F)
    (e : Fin m ≃ Fin n) : Set.hammingMinDist (codeOfPoints (G ∘ e) : Set (Fin m → F)) =
      Set.hammingMinDist (codeOfPoints G : Set (Fin n → F)) := by
  have himg : (codeOfPoints (G ∘ e) : Set (Fin m → F)) =
      (fun c : Fin n → F ↦ c ∘ e) '' (codeOfPoints G : Set (Fin n → F)) := by
    ext c; simp only [SetLike.mem_coe, mem_codeOfPoints_iff, Set.mem_image, Function.comp_apply]
    exact ⟨fun ⟨a, hc⟩ ↦ ⟨fun j ↦ ∑ i, a i * (G j).rep i, ⟨a, rfl⟩, hc⟩,
      fun ⟨_, ⟨a, rfl⟩, hc⟩ ↦ ⟨a, hc⟩⟩
  rw [himg]; refine Set.hammingMinDist_image (fun c : Fin n → F ↦ c ∘ e) fun _ _ _ _ _ ↦ ?_
  simp only [hammingDist, Function.comp_apply]; refine Finset.card_bij (fun r _ ↦ e r)
    (fun _ hr ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hr)
    (fun _ _ _ _ hEq ↦ e.injective hEq)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)
private lemma one_le_hammingMinDist_codeOfPoints [DecidableEq F] {G : Fin n → PG k F}
    (hk : 1 ≤ k) (hG : HasFullProjectiveRank G) :
    1 ≤ Set.hammingMinDist (codeOfPoints G : Set (Fin n → F)) := by
  have hne : codeOfPoints G ≠ ⊥ := fun hbot ↦ by
    have hfin := finrank_codeOfPoints_eq hG; rw [hbot, finrank_bot] at hfin; omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact Set.hammingMinDist_pos_iff.mpr ⟨0, (codeOfPoints G).zero_mem, c, hc, hc0.symm⟩
/-- Any subset $S$ of size $|S| \ge n - d + 1$ spans $\mathrm{PG}(k-1, F)$. -/
theorem projectiveSpan_image_eq_univ_of_card_ge [DecidableEq F] {G : Fin n → PG k F} (hk : 1 ≤ k)
    (hG : HasFullProjectiveRank G) {S : Finset (Fin n)}
    (hs : n - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F)) + 1 ≤ S.card) :
    projectiveSpan (G '' (S : Set (Fin n))) = Set.univ := by
  have hd1 := one_le_hammingMinDist_codeOfPoints hk hG; let W := ⨆ j ∈ S, (G j).submodule
  suffices hW : W = ⊤ by
    rw [Set.eq_univ_iff_forall]; intro P; rw [mem_projectiveSpan_iff, iSup_image]
    change P.submodule ≤ W; rw [hW]; exact le_top
  by_contra hW_ne; obtain ⟨φ, z, hφz, hWφ⟩ := Submodule.exists_dual_apply_eq_one_of_ne_top hW_ne
  let a (i : Fin k) : F := φ (Pi.single i 1)
  have hφ_eq (v : Fin k → F) : ∑ i : Fin k, a i * v i = φ v := by
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show Pi.single i (v i) =
      v i • Pi.single i (1 : F) by ext m; by_cases hm : m = i <;> simp [hm],
      map_smul, smul_eq_mul, mul_comm]
  have ha_ne : a ≠ 0 := fun ha0 ↦ one_ne_zero (hφz.symm.trans (by rw [← hφ_eq z, ha0]; simp))
  let c : Fin n → F := (generatorMatrixOfPoints G).vecMulLinear a
  have hc_mem : c ∈ codeOfPoints G := by
    rw [codeOfPoints_def, Matrix.generatedBy_def]; exact LinearMap.mem_range_self _ a
  have hc_ne : c ≠ 0 := fun hc0 ↦ ha_ne (vecMulLinear_generatorMatrixOfPoints_injective hG
    (hc0.trans (map_zero (generatorMatrixOfPoints G).vecMulLinear).symm))
  have hd_le := Set.hammingMinDist_le_hammingNorm (codeOfPoints G).zero_mem hc_mem hc_ne
  have hsupp : Finset.univ.filter (fun j : Fin n ↦ c j ≠ 0) ⊆ Sᶜ := fun j hj ↦
    Finset.mem_compl.mpr fun hjS ↦ (Finset.mem_filter.mp hj).2 <| by
      have hker : φ ((G j).rep) = 0 := hWφ (le_biSup (fun r ↦ (G r).submodule) hjS
        (by rw [Projectivization.submodule_eq]; exact Submodule.subset_span rfl))
      simpa [c, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, hφ_eq] using hker
  have hnorm_le : hammingNorm c ≤ n - S.card :=
    (Finset.card_le_card hsupp).trans (by rw [Finset.card_compl, Fintype.card_fin]); omega
/-- Every point $P$ satisfies $\alpha_P(\mathcal{G}, s) = \binom{n}{s}$ for $s \ge n - d + 1$. -/
theorem alpha_eq_choose_of_ge [DecidableEq F] {G : Fin n → PG k F} (hk : 1 ≤ k)
    (hG : HasFullProjectiveRank G) (P : PG k F) {s : ℕ}
    (hs : n - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F)) + 1 ≤ s) :
    alpha G P s = Nat.choose n s := by
  classical
  by_cases hsn : s ≤ n
  · rw [alpha_def, Finset.filter_true_of_mem fun S hS ↦ by
      rw [projectiveSpan_image_eq_univ_of_card_ge hk hG ((Finset.mem_powersetCard.mp hS).2 ▸ hs)]
      exact Set.mem_univ P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · have := alpha_le_choose G P s; have := Nat.choose_eq_zero_of_lt (by omega : n < s); omega
/-- Balancedness on fundamental points equalizes fundamental expectations. -/
theorem randomAccessExpectation_eq_of_isFundamentalBalanced {G : Fin n → PG k F}
    (hG : HasFullProjectiveRank G) (hBalF : IsFundamentalBalanced G) {E E' : PG k F}
    (hE : IsFundamentalPoint E) (hE' : IsFundamentalPoint E') :
    randomAccessExpectation G E = randomAccessExpectation G E' := by
  rw [randomAccessExpectation_eq_harmonic_sub_sum hG E,
    randomAccessExpectation_eq_harmonic_sub_sum hG E']
  exact congr_arg _ (Finset.sum_congr rfl fun s hs ↦ by
    rw [(isFundamentalBalanced_def G).mp hBalF E E' hE hE' s hs])
/-- Balancedness on non-fundamental points equalizes non-fundamental expectations. -/
theorem randomAccessExpectation_eq_of_isNonFundamentalBalanced {G : Fin n → PG k F}
    (hG : HasFullProjectiveRank G) (hBalN : IsNonFundamentalBalanced G) {i j : Fin n}
    (hi : IsNonFundamentalPoint (G i)) (hj : IsNonFundamentalPoint (G j)) :
    randomAccessExpectation G (G i) = randomAccessExpectation G (G j) := by
  rw [randomAccessExpectation_eq_harmonic_sub_sum hG (G i),
    randomAccessExpectation_eq_harmonic_sub_sum hG (G j)]
  exact congr_arg _ (Finset.sum_congr rfl fun s hs ↦ by
    rw [(isNonFundamentalBalanced_def G).mp hBalN i j hi hj s hs])
/-- Difference of expectations truncated at $n - d$ via minimum code distance $d$. -/
theorem randomAccessExpectation_sub_eq_sum_Icc [DecidableEq F] {G : Fin n → PG k F} (hk : 1 ≤ k)
    (hG : HasFullProjectiveRank G) (P Q : PG k F) :
    randomAccessExpectation G Q - randomAccessExpectation G P =
      ∑ s ∈ Finset.Icc 1 (n - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F))),
        ((alpha G P s : ℝ) - (alpha G Q s : ℝ)) / (Nat.choose (n - 1) s : ℝ) := by
  have hd1 := one_le_hammingMinDist_codeOfPoints hk hG
  rw [randomAccessExpectation_eq_harmonic_sub_sum hG Q,
    randomAccessExpectation_eq_harmonic_sub_sum hG P, sub_sub_sub_cancel_left,
    ← Finset.sum_sub_distrib]; simp_rw [← sub_div]; symm
  refine Finset.sum_subset (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_Ico]; omega)
    fun s hs hnot ↦ ?_
  have hs' : n - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F)) + 1 ≤ s := by
    rw [Finset.mem_Ico] at hs; rw [Finset.mem_Icc] at hnot; omega
  rw [alpha_eq_choose_of_ge hk hG P hs', alpha_eq_choose_of_ge hk hG Q hs', sub_self, zero_div]
private lemma card_filter_isFundamentalPoint {G : Fin n → PG k F}
    [DecidablePred (fun r : Fin n ↦ IsFundamentalPoint (G r))] (hInj : Function.Injective G)
    (hFund : ∀ m : Fin k, fundamentalPoint F m ∈ Set.range G) :
    (Finset.univ.filter (fun r : Fin n ↦ IsFundamentalPoint (G r))).card = k := by
  classical
  let Fset := Finset.univ.filter (fun r : Fin n ↦ IsFundamentalPoint (G r))
  have himg : Finset.image G Fset = fundamentalPointFinset F k := by
    ext P; simp only [Fset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_fundamentalPointFinset_iff]; refine ⟨fun ⟨r, hr, hEq⟩ ↦ hEq ▸ hr, fun hP ↦ ?_⟩
    rcases isFundamentalPoint_iff.mp hP with ⟨m, rfl⟩; rcases hFund m with ⟨r, hr⟩
    exact ⟨r, hr.symm ▸ isFundamentalPoint_fundamentalPoint m, hr⟩
  rw [← Finset.card_image_of_injective Fset hInj, himg, fundamentalPointFinset_def]
  simp [Finset.card_image_of_injective _ fundamentalPoint_injective]
/-- Fundamental expectation $\mathbb{E}[\tau_E(\mathcal{G})] = k - \frac{n - k}{n} \delta$. -/
theorem randomAccessExpectation_eq_sub_delta [DecidableEq F] {G : Fin n → PG k F}
    (hInj : Function.Injective G) (hG : HasFullProjectiveRank G)
    (hFund : ∀ m : Fin k, fundamentalPoint F m ∈ Set.range G) (hBalF : IsFundamentalBalanced G)
    (hBalN : IsNonFundamentalBalanced G) {E : PG k F} (hE : IsFundamentalPoint E) {j : Fin n}
    (hj : IsNonFundamentalPoint (G j)) :
    randomAccessExpectation G E = (k : ℝ) - (((n : ℝ) - (k : ℝ)) / (n : ℝ)) *
      ∑ s ∈ Finset.Icc 1 (n - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F))),
        ((alpha G E s : ℝ) - (alpha G (G j) s : ℝ)) / (Nat.choose (n - 1) s : ℝ) := by
  classical
  rcases isFundamentalPoint_iff.mp hE with ⟨m₀, -⟩; have hk1 : 1 ≤ k := by have := m₀.is_lt; omega
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := j.is_lt; omega : n ≠ 0)
  let Fset := Finset.univ.filter (fun r : Fin n ↦ IsFundamentalPoint (G r))
  let Nset := Finset.univ.filter (fun r : Fin n ↦ ¬IsFundamentalPoint (G r))
  have hFcard : Fset.card = k := card_filter_isFundamentalPoint hInj hFund
  have hkn : k ≤ n := hFcard ▸ (Finset.card_le_univ Fset |>.trans (by simp))
  have hNcard : Nset.card = n - k := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun r : Fin n ↦ IsFundamentalPoint (G r))
    rw [Finset.card_univ, Fintype.card_fin] at htot; dsimp [Fset, Nset] at hFcard ⊢; omega
  have hsumF : (∑ r ∈ Fset, randomAccessExpectation G (G r)) =
      (k : ℝ) * randomAccessExpectation G E := by
    rw [Finset.sum_congr rfl fun r hr ↦ randomAccessExpectation_eq_of_isFundamentalBalanced hG
      hBalF (Finset.mem_filter.mp hr).2 hE, Finset.sum_const, hFcard, nsmul_eq_mul]
  have hsumN : (∑ r ∈ Nset, randomAccessExpectation G (G r)) =
      ((n : ℝ) - (k : ℝ)) * randomAccessExpectation G (G j) := by
    rw [Finset.sum_congr rfl fun r hr ↦ randomAccessExpectation_eq_of_isNonFundamentalBalanced hG
      hBalN (isNonFundamentalPoint_iff.mpr (Finset.mem_filter.mp hr).2) hj, Finset.sum_const,
      hNcard, nsmul_eq_mul, Nat.cast_sub hkn]
  have htot := sum_randomAccessExpectation_eq G hG
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun r : Fin n ↦ IsFundamentalPoint (G r)), hsumF, hsumN] at htot
  set δ : ℝ := ∑ s ∈ Finset.Icc 1 (n - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F))),
    ((alpha G E s : ℝ) - (alpha G (G j) s : ℝ)) / (Nat.choose (n - 1) s : ℝ)
  have hgap : randomAccessExpectation G (G j) - randomAccessExpectation G E = δ :=
    randomAccessExpectation_sub_eq_sum_Icc hk1 hG E (G j); rw [eq_add_of_sub_eq hgap] at htot
  have hlin : (n : ℝ) * randomAccessExpectation G E =
      (k : ℝ) * (n : ℝ) - ((n : ℝ) - (k : ℝ)) * δ := by ring_nf at htot ⊢; linarith
  exact mul_left_cancel₀ hn_ne (by rw [hlin]; field_simp)
/-- Worst-case fundamental expectation `maxFundamentalExpectation G` via the gap $\delta$. -/
theorem maxFundamentalExpectation_eq_sub_delta [DecidableEq F] {G : Fin n → PG k F}
    (hInj : Function.Injective G) (hG : HasFullProjectiveRank G)
    (hFund : ∀ m : Fin k, fundamentalPoint F m ∈ Set.range G) (hBalF : IsFundamentalBalanced G)
    (hBalN : IsNonFundamentalBalanced G) {E : PG k F} (hE : IsFundamentalPoint E) {j : Fin n}
    (hj : IsNonFundamentalPoint (G j)) :
    maxFundamentalExpectation G = (k : ℝ) - (((n : ℝ) - (k : ℝ)) / (n : ℝ)) *
      ∑ s ∈ Finset.Icc 1 (n - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F))),
        ((alpha G E s : ℝ) - (alpha G (G j) s : ℝ)) / (Nat.choose (n - 1) s : ℝ) := by
  rcases isFundamentalPoint_iff.mp hE with ⟨m₀, rfl⟩; rcases hFund m₀ with ⟨i₀, hi₀⟩
  refine maxFundamentalExpectation_eq_of_forall_eq G _
    ⟨i₀, hi₀.symm ▸ isFundamentalPoint_fundamentalPoint m₀⟩ fun i hi ↦ ?_
  rw [randomAccessExpectation_eq_of_isFundamentalBalanced hG hBalF hi hE]
  exact randomAccessExpectation_eq_sub_delta hInj hG hFund hBalF hBalN hE hj
/-- When $n = k$ and $\mathcal{G}$ contains all $k$ fundamental points, expectation is $k$. -/
theorem randomAccessExpectation_eq_of_card_eq_rank {G : Fin n → PG k F}
    (hInj : Function.Injective G) (hG : HasFullProjectiveRank G)
    (hFund : ∀ m : Fin k, fundamentalPoint F m ∈ Set.range G) (hBalF : IsFundamentalBalanced G)
    (hnk : n = k) {E : PG k F} (hE : IsFundamentalPoint E) :
    randomAccessExpectation G E = (k : ℝ) := by
  classical
  rcases isFundamentalPoint_iff.mp hE with ⟨m₀, -⟩
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := m₀.is_lt; omega : n ≠ 0)
  have hall : Finset.univ.filter (fun r : Fin n ↦ IsFundamentalPoint (G r)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [card_filter_isFundamentalPoint hInj hFund, Finset.card_univ, Fintype.card_fin, hnk])
  have hconst : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      randomAccessExpectation G (G r) = randomAccessExpectation G E := fun r hr ↦ by
    rw [← hall, Finset.mem_filter] at hr
    exact randomAccessExpectation_eq_of_isFundamentalBalanced hG hBalF hr.2 hE
  have htot := sum_randomAccessExpectation_eq G hG
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htot; exact mul_left_cancel₀ hn_ne (by linarith)
/-- Finite-set fundamental expectation gap formula for $S$ enumerated injectively by $G$. -/
theorem randomAccessExpectationSet_eq_sub_delta [DecidableEq F] {G : Fin n → PG k F}
    {S : Finset (PG k F)} (hInj : Function.Injective G) (hS : Set.range G = (S : Set (PG k F)))
    (hG : HasFullProjectiveRankSet S) (hFund : fundamentalPointSet F k ⊆ (S : Set (PG k F)))
    (hBalF : IsFundamentalBalancedSet S) (hBalN : IsNonFundamentalBalancedSet S)
    {E Q : PG k F} (hE : IsFundamentalPoint E) (hQS : Q ∈ S) (hQ : IsNonFundamentalPoint Q) :
    randomAccessExpectationSet S E = (k : ℝ) - (((S.card : ℝ) - (k : ℝ)) / (S.card : ℝ)) *
      ∑ s ∈ Finset.Icc 1 (S.card - Set.hammingMinDist (codeOfPoints G : Set (Fin n → F))),
        ((alphaSet S E s : ℝ) - (alphaSet S Q s : ℝ)) / (Nat.choose (S.card - 1) s : ℝ) := by
  classical
  rcases image_univ_and_card_of_range hInj hS with ⟨himg, hcard⟩
  have hRank : HasFullProjectiveRank G := by
    rw [hasFullProjectiveRank_def, hS, ← hasFullProjectiveRankSet_def]; exact hG
  have hFundG : ∀ m : Fin k, fundamentalPoint F m ∈ Set.range G := fun m ↦
    hS.symm ▸ hFund (mem_fundamentalPointSet_iff.mpr (isFundamentalPoint_fundamentalPoint m))
  have hBalFG : IsFundamentalBalanced G := (isFundamentalBalanced_def G).mpr
    fun E₁ E₂ hE₁ hE₂ s hs ↦ by
      rw [alpha_eq_alphaSet hInj himg E₁ s, alpha_eq_alphaSet hInj himg E₂ s]
      exact (isFundamentalBalancedSet_def S).mp hBalF E₁ E₂ hE₁ hE₂ s (hcard.symm ▸ hs)
  have hBalNG : IsNonFundamentalBalanced G := (isNonFundamentalBalanced_def G).mpr
    fun i₁ i₂ hi₁ hi₂ s hs ↦ by
      rw [alpha_eq_alphaSet hInj himg (G i₁) s, alpha_eq_alphaSet hInj himg (G i₂) s]
      exact (isNonFundamentalBalancedSet_def S).mp hBalN
        (G i₁) (Finset.mem_coe.mp (hS ▸ Set.mem_range_self i₁))
        (G i₂) (Finset.mem_coe.mp (hS ▸ Set.mem_range_self i₂)) hi₁ hi₂ s (hcard.symm ▸ hs)
  rcases hS ▸ Finset.mem_coe.mpr hQS with ⟨j, rfl⟩
  rw [← randomAccessExpectation_eq_randomAccessExpectationSet hInj hS E,
    randomAccessExpectation_eq_sub_delta hInj hRank hFundG hBalFG hBalNG hE hQ, hcard]
  exact congr_arg _ (congr_arg _ (Finset.sum_congr rfl fun s _ ↦ by
    rw [alpha_eq_alphaSet hInj himg E s, alpha_eq_alphaSet hInj himg (G j) s]))
end FieldResults
end Papers.arxiv_2411_08924
end
