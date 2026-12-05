module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.EvenStabilizer

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gale-Evenness Boundary Expansion of Signed Volume

Expands `plSig hn x (signedVolWord d).ofShuffle` into a signed sum of `d × d` minors indexed by
`galeBoundaryFacets d n` (`plSig_signedVolWord_eq_sum_galeEvenness`), together with basic
multiplicativity helpers for `permPolyEquiv` and `galeParity`, supporting Section 3 of
Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*
(`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `galeParity`, `even_galeParity_iff`: parity invariant of a Gale-even facet index set.
- `galeBoundaryFacets`, `mem_galeBoundaryFacets_iff`: finite set of `GaleEvenness d n` facets.
- `permPolyEquiv_mul`, `permPolyEquiv_inv_apply`: permutation action composition identities.
- `plSig_signedVolWord_eq_sum_galeEvenness`: exact signed Gale-boundary minor expansion of
  `⟨S(x), vol_d⟩`.

## Source correspondence

Supports the signed-volume stabilizer analysis in Section 3 (`prop:eq rel on pwl`, L463–490) of
`lotter-preiss.tex`.

## Formalization Notes

None for the boundary expansion identity proved here.
-/

public section

namespace Papers.arxiv_2412_11283

open Finset
open scoped BigOperators

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Parity invariant `# {i ∈ I | j₀ < i}` for any witness `j₀ ∉ I` (`0` if `I = univ`). -/
noncomputable def galeParity (n : ℕ) (I : Finset (Fin n)) : ℕ := by
  classical exact if h : (Finset.univ \ I).Nonempty then (I.filter (h.choose < ·)).card else 0

/-- For a Gale-even set `I` and any `j ∉ I`, `Even (galeParity n I)` agrees with
`Even (I.filter (j < ·)).card`. -/
theorem even_galeParity_iff {d n : ℕ} {I : Finset (Fin n)} (hG : GaleEvenness d n I)
    {j : Fin n} (hj : j ∉ I) : Even (galeParity n I) ↔ Even (I.filter (j < ·)).card := by
  classical
  have hne : (Finset.univ \ I).Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  dsimp only [galeParity]; rw [dite_eq_left hne]
  exact (galeEvenness_iff.mp hG).2 _ (Finset.mem_sdiff.mp hne.choose_spec).2 j hj

/-- All `I : Finset (Fin n)` satisfying `GaleEvenness d n I`. -/
noncomputable def galeBoundaryFacets (d n : ℕ) : Finset (Finset (Fin n)) := by
  classical exact Finset.univ.filter (GaleEvenness d n)

/-- Membership in `galeBoundaryFacets d n` holds iff `GaleEvenness d n I`. -/
@[simp] theorem mem_galeBoundaryFacets_iff {d n : ℕ} {I : Finset (Fin n)} :
    I ∈ galeBoundaryFacets d n ↔ GaleEvenness d n I := by
  classical rw [galeBoundaryFacets, Finset.mem_filter, and_iff_right (Finset.mem_univ I)]

private lemma neg_one_pow_eq_of_even_iff_gb {a b : ℕ} (h : Even a ↔ Even b) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha <;> [have hb := h.mp ha; have hb :=
    Nat.not_even_iff_odd.mp (mt h.mpr (Nat.not_even_iff_odd.mpr ha))] <;>
    rw [ha.neg_one_pow, hb.neg_one_pow]

/-- Multiplicativity of `permPolyEquiv d n` under composition in `Equiv.Perm (Fin n)`. -/
theorem permPolyEquiv_mul (d n : ℕ) (a b : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin n × Fin d) ℝ) :
    permPolyEquiv d n (a * b) P = permPolyEquiv d n a (permPolyEquiv d n b P) := by
  refine MvPolynomial.funext fun z ↦ ?_
  let x : Fin n → Pt d := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
  have hz : (fun p : Fin n × Fin d ↦ x p.1 p.2) = z := funext fun _ ↦ rfl
  simp only [← MvPolynomial.aeval_eq_eval, ← hz, aeval_permPolyEquiv, permPts_mul, mul_inv_rev]

/-- Left cancellation of `permPolyEquiv d n a⁻¹` against `permPolyEquiv d n a`. -/
theorem permPolyEquiv_inv_apply (d n : ℕ) (a : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin n × Fin d) ℝ) :
    permPolyEquiv d n a⁻¹ (permPolyEquiv d n a P) = P := by
  rw [← permPolyEquiv_mul, inv_mul_cancel, permPolyEquiv_one]; rfl

private lemma sum_neg_one_pow_fin_id : ∀ L : ℕ,
    ∑ s : Fin (L + 1), (-1 : ℝ) ^ s.1 = if Even L then 1 else 0
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [sum_neg_one_pow_fin_id k]
    rcases Nat.even_or_odd k with hk | hk
    · have ho : Odd (k + 1) := hk.add_one
      simp [hk, Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]
    · have he : Even (k + 1) := hk.add_odd odd_one
      simp [Nat.not_even_iff_odd.mpr hk, he, he.neg_one_pow]

private lemma sum_neg_one_pow_fin (L : ℕ) :
    ∑ s : Fin (L + 1), (-1 : ℝ) ^ (L - s.1) = if Even L then 1 else 0 := by
  rw [Fintype.sum_equiv Fin.revPerm _ (fun s : Fin (L + 1) ↦ (-1 : ℝ) ^ s.1) fun s ↦ by
    simp [Fin.val_rev]]
  exact sum_neg_one_pow_fin_id L

private def ValidEps {m n : ℕ} (c : Fin m → Fin n) (ε : Fin m → Bool) : Prop :=
  (∀ r : Fin m, ε r = true → 0 < (c r).1) ∧
  (∀ r : Fin m, ε r = false → (c r).1 + 1 < n) ∧
  (∀ r : Fin m, ∀ hr : r.1 + 1 < m, (c ⟨r.1 + 1, hr⟩).1 = (c r).1 + 1 →
    ¬ (ε r = false ∧ ε ⟨r.1 + 1, hr⟩ = true))

private noncomputable def validEpsSum {m n : ℕ} (c : Fin m → Fin n) : ℝ := by
  classical
  exact ∑ ε : Fin m → Bool with ValidEps c ε, ∏ r : Fin m, if ε r then (1 : ℝ) else -1

private lemma validEpsSum_contiguous {L n : ℕ} (hL : 1 ≤ L) (c : Fin L → Fin n)
    (hcontig : ∀ r : Fin L, ∀ hr : r.1 + 1 < L, (c ⟨r.1 + 1, hr⟩).1 = (c r).1 + 1) :
    validEpsSum c =
      if (c ⟨0, hL⟩).1 = 0 then
        if (c ⟨L - 1, by omega⟩).1 + 1 = n then 0 else (-1 : ℝ) ^ L
      else if (c ⟨L - 1, by omega⟩).1 + 1 = n then 1
      else if Even L then 1 else 0 := by
  classical
  have hcval (r : Fin L) : (c r).1 = (c ⟨0, hL⟩).1 + r.1 := by
    obtain ⟨k, hk⟩ := r; dsimp only
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := ih (by omega)
      have hc := hcontig ⟨k, by omega⟩ hk
      dsimp only at hc; omega
  let p (s : Fin (L + 1)) (i : Fin L) : Bool := decide (i.1 < s.1)
  have hp_inj : Function.Injective p := by
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have h1 := congrFun hab ⟨a.1, by have := b.isLt; omega⟩; simp [p, h] at h1
    · have h1 := congrFun hab ⟨b.1, by have := a.isLt; omega⟩; simp [p, h] at h1
  let S : Finset (Fin (L + 1)) := Finset.univ.filter fun s ↦ ValidEps c (p s)
  have hbij : Finset.univ.filter (ValidEps c) = S.image p := by
    ext ε; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
    refine ⟨fun hε ↦ ?_, fun ⟨s, hs, hse⟩ ↦ hse ▸ hs⟩
    have hanti : ∀ (a b : ℕ) (ha : a < L) (hb : b < L),
        a ≤ b → ε ⟨a, ha⟩ = false → ε ⟨b, hb⟩ = false := by
      intro a b ha hb hij hi
      induction b with
      | zero =>
        rw [show (⟨a, ha⟩ : Fin L) = ⟨0, hb⟩ from Fin.ext (Nat.le_zero.mp hij)] at hi
        exact hi
      | succ k ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact hi
        · have hk := ih (by omega) (by omega)
          by_contra htrue
          have htb : ε ⟨k + 1, hb⟩ = true := Bool.eq_true_of_not_eq_false htrue
          exact hε.2.2 ⟨k, by omega⟩ hb (hcontig ⟨k, by omega⟩ hb) ⟨hk, htb⟩
    let F := Finset.univ.filter fun i : Fin L ↦ ε i = true
    by_cases hF : F.Nonempty
    · let s₀ := (F.max' hF).1 + 1
      have hs₀ : s₀ < L + 1 := by have := (F.max' hF).isLt; omega
      have hpeq : p ⟨s₀, hs₀⟩ = ε := by
        ext i; simp only [p]
        by_cases hi : ε i = true
        · have hle := F.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          simp [hi, show i.1 < s₀ by omega]
        · have hif := Bool.eq_false_of_not_eq_true hi
          have hnot : ¬ i.1 < s₀ := fun hlt' ↦ by
            have hf := hanti i.1 (F.max' hF).1 i.isLt (F.max' hF).isLt (Nat.le_of_lt_succ hlt') hif
            have hm := (Finset.mem_filter.mp (F.max'_mem hF)).2
            rw [hf] at hm; cases hm
          simp [hif, hnot]
      exact ⟨⟨s₀, hs₀⟩, hpeq.symm ▸ hε, hpeq⟩
    · have hpeq : p 0 = ε := by
        ext i; simp only [p, Fin.val_zero, Nat.not_lt_zero, decide_false]
        by_contra hne
        have ht : ε i = true := by
          cases h : ε i
          · exact False.elim (hne h.symm)
          · rfl
        exact hF ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩
      exact ⟨0, hpeq.symm ▸ hε, hpeq⟩
  dsimp only [validEpsSum]
  rw [hbij, Finset.sum_image (fun a _ b _ h ↦ hp_inj h)]
  have hprod (s : Fin (L + 1)) :
      (∏ r : Fin L, if p s r then (1 : ℝ) else -1) = (-1 : ℝ) ^ (L - s.1) := by
    have hpart : (∏ r : Fin L, if p s r then (1 : ℝ) else -1) =
        (∏ r ∈ Finset.univ.filter (fun r : Fin L ↦ r.1 < s.1), if p s r then (1 : ℝ) else -1) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin L ↦ ¬ r.1 < s.1),
          if p s r then (1 : ℝ) else -1) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin L ↦ r.1 < s.1) _).symm
    have hl : (∏ r ∈ Finset.univ.filter (fun r : Fin L ↦ r.1 < s.1),
        if p s r then (1 : ℝ) else -1) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by simp [p, (Finset.mem_filter.mp hr).2]
    have hr : (∏ r ∈ Finset.univ.filter (fun r : Fin L ↦ ¬ r.1 < s.1),
        if p s r then (1 : ℝ) else -1) =
        ∏ _ ∈ Finset.univ.filter (fun r : Fin L ↦ ¬ r.1 < s.1), (-1 : ℝ) :=
      Finset.prod_congr rfl fun r hr ↦ by simp [p, (Finset.mem_filter.mp hr).2]
    rw [hpart, hl, one_mul, hr, Finset.prod_const]; congr 1
    have hsub := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin L))) (p := fun r ↦ r.1 < s.1)
    rw [Finset.card_univ, Fintype.card_fin] at hsub
    have hlt : (Finset.univ.filter (fun r : Fin L ↦ r.1 < s.1)).card = s.1 := by
      have hsle : s.1 ≤ L := Nat.le_of_lt_succ s.isLt
      have himg : Finset.univ.filter (fun r : Fin L ↦ r.1 < s.1) =
          (Finset.range s.1).attach.image fun t ↦
            ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨r.1, h, Fin.ext rfl⟩, fun ⟨_, hm, hrm⟩ ↦ hrm ▸ hm⟩
      rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (Fin.mk.inj h),
        Finset.card_attach, Finset.card_range]
    omega
  have hs_iff (s : Fin (L + 1)) : s ∈ S ↔
      (s.1 = 0 ∨ 0 < (c ⟨0, hL⟩).1) ∧ (s.1 = L ∨ (c ⟨L - 1, by omega⟩).1 + 1 < n) := by
    dsimp only [S]
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    dsimp only [ValidEps, p]
    refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ⟨?_, ?_, ?_⟩⟩
    · by_cases hs0 : s.1 = 0
      · exact Or.inl hs0
      · exact Or.inr (h1 ⟨0, hL⟩ (decide_eq_true (Nat.pos_of_ne_zero hs0)))
    · by_cases hsL : s.1 = L
      · exact Or.inl hsL
      · have hlt : ¬ L - 1 < s.1 := by have := s.isLt; omega
        exact Or.inr (h2 ⟨L - 1, by omega⟩ (decide_eq_false hlt))
    · intro r hr; have hr' : r.1 < s.1 := of_decide_eq_true hr
      rcases ha with hs0 | hpos; · omega
      · rw [hcval r]; omega
    · intro r hr; have hr' : ¬ r.1 < s.1 := of_decide_eq_false hr
      rcases hb with hsL | hlt; · have := r.isLt; omega
      · have hle : (c r).1 ≤ (c ⟨L - 1, by omega⟩).1 := by
          have := r.isLt; rw [hcval r, hcval ⟨L - 1, by omega⟩]; dsimp only; omega
        omega
    · intro r hr _ hpair
      have h1 : r.1 < s.1 := by by_contra hlt; simp [hlt] at hpair; omega
      have h2 : ¬ r.1 + 1 < s.1 := fun hlt ↦ by simp [hlt] at hpair; omega
      exact (of_decide_eq_false hpair.1) h1
  have hlt_n := (c ⟨L - 1, by omega⟩).isLt
  have hS_sum : ∑ s ∈ S, (-1 : ℝ) ^ (L - s.1) =
      if (c ⟨0, hL⟩).1 = 0 then
        if (c ⟨L - 1, by omega⟩).1 + 1 = n then 0 else (-1 : ℝ) ^ L
      else if (c ⟨L - 1, by omega⟩).1 + 1 = n then 1
      else if Even L then 1 else 0 := by
    by_cases h0 : (c ⟨0, hL⟩).1 = 0 <;> by_cases hn : (c ⟨L - 1, by omega⟩).1 + 1 = n
    · have hsemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
        have := (hs_iff s).mp hs; have hlt := s.isLt
        have hcL := hcval ⟨L - 1, by omega⟩; dsimp only at hcL; omega
      simp [h0, hn, hsemp]
    · have hS0 : S = {0} := Finset.ext fun s ↦ by
        rw [hs_iff s, Finset.mem_singleton]
        refine ⟨fun ⟨ha, _⟩ ↦ Fin.ext ?_, fun hs ↦ by
          subst hs; have hcL := hcval ⟨L - 1, by omega⟩; dsimp only at hcL; simp; omega⟩
        rcases ha with hs0 | hpos; · exact hs0
        · omega
      simp [h0, hn, hS0]
    · have hSL : S = {⟨L, Nat.lt_succ_self L⟩} := Finset.ext fun s ↦ by
        rw [hs_iff s, Finset.mem_singleton]
        refine ⟨fun ⟨_, hb⟩ ↦ Fin.ext (by dsimp; omega), fun hs ↦ by
          subst hs; simp; have := hcval ⟨L - 1, by omega⟩; dsimp only at this; omega⟩
      simp [h0, hn, hSL]
    · have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun s ↦
        (hs_iff s).mpr ⟨Or.inr (Nat.pos_of_ne_zero h0), Or.inr (by omega)⟩
      simp [h0, hn, hSu, sum_neg_one_pow_fin L]
  rw [← hS_sum]
  exact Finset.sum_congr rfl fun s _ ↦ hprod s

private lemma validEpsSum_eq (n : ℕ) : ∀ m : ℕ, m + 1 ≤ n → ∀ c : Fin m → Fin n,
    StrictMono c → validEpsSum c =
      ∑ I : galeBoundaryFacets m n,
        if Finset.univ.image c = I.1 then (-1 : ℝ) ^ (m + galeParity n I.1) else 0 := by
  classical
  have hrhs : ∀ (m' : ℕ) (c' : Fin m' → Fin n) (I0 : Finset (Fin n)),
      I0 = Finset.univ.image c' →
      (∑ I : galeBoundaryFacets m' n,
        if Finset.univ.image c' = I.1 then (-1 : ℝ) ^ (m' + galeParity n I.1) else 0) =
      if GaleEvenness m' n I0 then (-1 : ℝ) ^ (m' + galeParity n I0) else 0 := by
    intro m' c' I0 hI0; subst hI0
    by_cases hG : GaleEvenness m' n (Finset.univ.image c')
    · have hm : Finset.univ.image c' ∈ galeBoundaryFacets m' n := mem_galeBoundaryFacets_iff.mpr hG
      rw [ite_eq_left hG, Fintype.sum_eq_single ⟨Finset.univ.image c', hm⟩ fun I hne ↦ by
        rw [ite_eq_right fun h ↦ hne (Subtype.ext h.symm)]]
      simp
    · rw [ite_eq_right hG, Fintype.sum_eq_zero]; intro I; rw [ite_eq_right]
      intro heq; exact hG (heq ▸ mem_galeBoundaryFacets_iff.mp I.2)
  intro m; induction m using Nat.strong_induction_on with | _ m ih =>
  intro hmn c hc_mono
  rw [hrhs m c _ rfl]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have himg : (Finset.univ.image c : Finset (Fin n)) = ∅ := by simp
    have hg0 : GaleEvenness 0 n (∅ : Finset (Fin n)) :=
      galeEvenness_iff.mpr ⟨rfl, fun _ _ _ _ ↦ Iff.rfl⟩
    have hpar : Even (galeParity n (∅ : Finset (Fin n))) := by
      dsimp [galeParity]; split_ifs <;> simp
    have hve : validEpsSum c = 1 := by
      dsimp [validEpsSum]
      have hU : Finset.univ.filter (ValidEps c) = {fun i ↦ Fin.elim0 i} := by
        ext ε; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
      rw [hU, Finset.sum_singleton]; simp
    rw [himg, ite_eq_left hg0, zero_add, hpar.neg_one_pow, hve]
  · let gaps : Finset (Fin m) :=
      Finset.univ.filter fun r : Fin m ↦ ∃ hr : r.1 + 1 < m, (c ⟨r.1 + 1, hr⟩).1 ≠ (c r).1 + 1
    let L0 : ℕ := if hgaps : gaps.Nonempty then (gaps.min' hgaps).1 + 1 else m
    obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = L0 := ⟨L0, rfl⟩
    have hL_ge : 1 ≤ L := by rw [hL_def]; dsimp [L0]; split_ifs <;> omega
    have hL_le : L ≤ m := by
      rw [hL_def]; dsimp [L0]; split_ifs with h
      · exact Nat.succ_le_of_lt (gaps.min' h).isLt
      · exact le_rfl
    have hcontig : ∀ r : Fin L, ∀ hr : r.1 + 1 < L,
        (c ⟨r.1 + 1, by omega⟩).1 = (c ⟨r.1, by omega⟩).1 + 1 := by
      intro r hr; by_contra hne
      have hr_m : r.1 + 1 < m := Nat.lt_of_lt_of_le hr hL_le
      have hr_lt : r.1 < m := Nat.lt_of_lt_of_le r.isLt hL_le
      have hr_mem : (⟨r.1, hr_lt⟩ : Fin m) ∈ gaps :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hr_m, hne⟩⟩
      by_cases hg : gaps.Nonempty
      · have hle : gaps.min' hg ≤ ⟨r.1, hr_lt⟩ := gaps.min'_le _ hr_mem
        have hL_eq : L = (gaps.min' hg).1 + 1 := hL_def.trans (dite_eq_left hg)
        have h1 : (gaps.min' hg).1 ≤ r.1 := hle
        omega
      · exact hg ⟨_, hr_mem⟩
    let c₁ : Fin L → Fin n := fun i ↦ c ⟨i.1, by omega⟩
    let c₂ : Fin (m - L) → Fin n := fun j ↦ c ⟨L + j.1, by omega⟩
    have hc2_mono : StrictMono c₂ := fun a b hab ↦ hc_mono (Fin.lt_def.mpr (by dsimp; omega))
    have hc1_val (r : Fin L) : (c ⟨r.1, by omega⟩).1 = (c ⟨0, hmpos⟩).1 + r.1 := by
      obtain ⟨k, hk⟩ := r; dsimp only
      induction k with
      | zero => simp
      | succ k ihk =>
        have hk' := ihk (by omega)
        have hc := hcontig ⟨k, by omega⟩ hk
        dsimp only at hc; omega
    let splitEquiv : Fin L ⊕ Fin (m - L) ≃ Fin m :=
      (finSumFinEquiv (m := L) (n := m - L)).trans (finCongr (Nat.add_sub_of_le hL_le))
    have hsplit_inl (i : Fin L) : (splitEquiv (Sum.inl i)).1 = i.1 := by simp [splitEquiv]
    have hsplit_inr (j : Fin (m - L)) : (splitEquiv (Sum.inr j)).1 = L + j.1 := by
      simp [splitEquiv]
    have hgap_L (hLm : L < m) : (c ⟨L - 1, by omega⟩).1 + 1 < (c ⟨L, hLm⟩).1 := by
      have hg : gaps.Nonempty := by
        by_contra hne; rw [hL_def] at hLm; simp [L0, hne] at hLm
      have hm := (Finset.mem_filter.mp (gaps.min'_mem hg)).2
      have hL_eq : L = (gaps.min' hg).1 + 1 := hL_def.trans (dite_eq_left hg)
      obtain ⟨hr, hne⟩ := hm
      have hle : (c (gaps.min' hg)).1 + 1 ≤ (c ⟨(gaps.min' hg).1 + 1, hr⟩).1 :=
        hc_mono (Fin.lt_def.mpr (Nat.lt_succ_self _))
      have ha : (⟨L - 1, by omega⟩ : Fin m) = gaps.min' hg := Fin.ext (by dsimp; omega)
      have hb : (⟨L, hLm⟩ : Fin m) = ⟨(gaps.min' hg).1 + 1, hr⟩ := Fin.ext (by dsimp; omega)
      rw [ha, hb]; omega
    have hvalid_split (ε : Fin m → Bool) : ValidEps c ε ↔
        ValidEps c₁ (fun i ↦ ε (splitEquiv (Sum.inl i))) ∧
        ValidEps c₂ (fun j ↦ ε (splitEquiv (Sum.inr j))) := by
      have he1 (i : Fin L) : ε (splitEquiv (Sum.inl i)) = ε ⟨i.1, by omega⟩ :=
        congrArg ε (Fin.ext (hsplit_inl i))
      have he2 (j : Fin (m - L)) : ε (splitEquiv (Sum.inr j)) = ε ⟨L + j.1, by omega⟩ :=
        congrArg ε (Fin.ext (hsplit_inr j))
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun i hi ↦ h1 _ (he1 i ▸ hi),
          fun i hi ↦ h2 _ (he1 i ▸ hi), fun i hi hci ↦ ?_⟩,
          ⟨fun j hj ↦ h1 _ (he2 j ▸ hj), fun j hj ↦ h2 _ (he2 j ▸ hj), fun j hj hcj ↦ ?_⟩⟩, ?_⟩
      · have hi_m : i.1 < m := Nat.lt_of_lt_of_le i.isLt hL_le
        have hi1_m : i.1 + 1 < m := Nat.lt_of_lt_of_le hi hL_le
        have hr' := h3 ⟨i.1, hi_m⟩ hi1_m hci
        simpa only [he1 i, he1 ⟨i.1 + 1, hi⟩] using hr'
      · have hjL : L + j.1 + 1 < m := by omega
        have hcj' : (c ⟨L + j.1 + 1, hjL⟩).1 = (c ⟨L + j.1, by omega⟩).1 + 1 := by
          simpa only [show (⟨L + j.1 + 1, hjL⟩ : Fin m) = ⟨L + (j.1 + 1), by omega⟩ from
            Fin.ext (by dsimp; omega)] using hcj
        have hr' := h3 ⟨L + j.1, by omega⟩ hjL hcj'
        have hsub1 : (⟨L + j.1 + 1, hjL⟩ : Fin m) = ⟨L + (j.1 + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hsub1] at hr'
        simpa only [he2 j, he2 ⟨j.1 + 1, hj⟩] using hr'
      · rintro ⟨⟨h1a, h2a, h3a⟩, ⟨h1b, h2b, h3b⟩⟩
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr hcr ↦ ?_⟩
        · by_cases hrl : r.1 < L
          · exact h1a ⟨r.1, hrl⟩ (by convert hr using 2; exact Fin.ext (hsplit_inl _))
          · have hrl' : L ≤ r.1 := Nat.le_of_not_lt hrl
            have hreq : splitEquiv (Sum.inr ⟨r.1 - L, by omega⟩) = r :=
              Fin.ext (by rw [hsplit_inr]; dsimp; omega)
            rw [← hreq] at hr
            have hce : c₂ ⟨r.1 - L, by omega⟩ = c r := congrArg c (Fin.ext (by dsimp; omega))
            exact hce ▸ h1b ⟨r.1 - L, by omega⟩ hr
        · by_cases hrl : r.1 < L
          · exact h2a ⟨r.1, hrl⟩ (by convert hr using 2; exact Fin.ext (hsplit_inl _))
          · have hrl' : L ≤ r.1 := Nat.le_of_not_lt hrl
            have hreq : splitEquiv (Sum.inr ⟨r.1 - L, by omega⟩) = r :=
              Fin.ext (by rw [hsplit_inr]; dsimp; omega)
            rw [← hreq] at hr
            have hce : c₂ ⟨r.1 - L, by omega⟩ = c r := congrArg c (Fin.ext (by dsimp; omega))
            exact hce ▸ h2b ⟨r.1 - L, by omega⟩ hr
        · by_cases hrL : r.1 + 1 < L
          · have hr' := h3a ⟨r.1, by omega⟩ hrL hcr
            simpa only [he1 ⟨r.1, by omega⟩, he1 ⟨r.1 + 1, hrL⟩] using hr'
          · by_cases heq : r.1 + 1 = L
            · have hLm : L < m := by omega
              have hgl := hgap_L hLm
              have he_a : r = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have he_b : (⟨r.1 + 1, hr⟩ : Fin m) = ⟨L, hLm⟩ := Fin.ext (by dsimp; omega)
              have hcr' : (c ⟨L, hLm⟩).1 = (c ⟨L - 1, by omega⟩).1 + 1 := by
                have h1 : c ⟨L, hLm⟩ = c ⟨r.1 + 1, hr⟩ := congrArg c he_b.symm
                have h2 : c ⟨L - 1, by omega⟩ = c r := congrArg c he_a.symm
                rw [h1, h2]; exact hcr
              omega
            · have hLr : L ≤ r.1 := by omega
              have hjb : r.1 - L + 1 < m - L := by omega
              have hcr2 : (c₂ ⟨r.1 - L + 1, hjb⟩).1 = (c₂ ⟨r.1 - L, by omega⟩).1 + 1 := by
                have hcA : (⟨L + (r.1 - L), by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
                have hcB : (⟨L + (r.1 - L + 1), by omega⟩ : Fin m) = ⟨r.1 + 1, hr⟩ :=
                  Fin.ext (by dsimp; omega)
                dsimp only [c₂]; rw [hcA, hcB]; exact hcr
              have hr' := h3b ⟨r.1 - L, by omega⟩ hjb hcr2
              dsimp only at hr'
              have hsub1 : (⟨L + (r.1 - L), by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
              have hsub2 : (⟨L + (r.1 - L + 1), by omega⟩ : Fin m) = ⟨r.1 + 1, hr⟩ :=
                Fin.ext (by dsimp; omega)
              rw [he2 ⟨r.1 - L, by omega⟩, he2 ⟨r.1 - L + 1, hjb⟩, hsub1, hsub2] at hr'
              exact hr'
    have hsum_split : validEpsSum c = validEpsSum c₁ * validEpsSum c₂ := by
      let eProd : (Fin m → Bool) ≃ (Fin L → Bool) × (Fin (m - L) → Bool) :=
        { toFun := fun ε ↦ (fun i ↦ ε (splitEquiv (Sum.inl i)), fun j ↦ ε (splitEquiv (Sum.inr j)))
          invFun := fun p r ↦ Sum.elim p.1 p.2 (splitEquiv.symm r)
          left_inv := fun ε ↦ funext fun r ↦ by
            obtain ⟨s, rfl⟩ := splitEquiv.surjective r; cases s <;> simp
          right_inv := fun ⟨p, q⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp) }
      dsimp only [validEpsSum]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun ε _ ↦ eProd ε) (fun ε hε ↦ by
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, eProd] at hε ⊢
        exact (hvalid_split ε).mp hε) (fun a _ b _ h ↦ eProd.injective h)
        (fun ⟨p, q⟩ hpq ↦ ⟨eProd.symm (p, q), by
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
          exact (hvalid_split _).mpr (by simpa [eProd] using hpq), eProd.apply_symm_apply _⟩)
        fun ε _ ↦ by
          refine (Fintype.prod_equiv splitEquiv
            (fun s ↦ if Sum.elim (eProd ε).1 (eProd ε).2 s then (1 : ℝ) else -1)
            (fun r ↦ if ε r then (1 : ℝ) else -1) fun s ↦ by cases s <;> rfl).symm.trans
            (Fintype.prod_sum_type _)
    have hc1_sum := validEpsSum_contiguous hL_ge c₁ fun i hi ↦ hcontig i hi
    have ih_c2 := ih (m - L) (by omega) (by omega) c₂ hc2_mono
    rw [hrhs _ c₂ _ rfl] at ih_c2
    let I := Finset.univ.image c
    let I₁ := Finset.univ.image c₁
    let I₂ := Finset.univ.image c₂
    have hI_card : I.card = m :=
      (Finset.card_image_of_injective _ hc_mono.injective).trans (Fintype.card_fin m)
    have hI1_card : I₁.card = L :=
      (Finset.card_image_of_injective _ (fun a b hab ↦ by
        have := hc_mono.injective hab; exact Fin.ext (Fin.mk.inj this))).trans (Fintype.card_fin L)
    have hI2_card : I₂.card = m - L :=
      (Finset.card_image_of_injective _ hc2_mono.injective).trans (Fintype.card_fin (m - L))
    have hI_union : I = I₁ ∪ I₂ := by
      ext y; simp only [I, I₁, I₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hr : r.1 < L
        · exact Or.inl ⟨⟨r.1, hr⟩, rfl⟩
        · exact Or.inr ⟨⟨r.1 - L, by omega⟩, congrArg c (Fin.ext (by dsimp; omega))⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨⟨i.1, by omega⟩, rfl⟩
        · exact ⟨⟨L + j.1, by omega⟩, rfl⟩
    rw [hsum_split, hc1_sum, ih_c2]
    have hc1_eq (i : Fin L) : (c₁ i).1 = (c ⟨0, hmpos⟩).1 + i.1 := hc1_val i
    have hc_eq_val (r : Fin m) (hrL : r.1 < L) : (c r).1 = (c ⟨0, hmpos⟩).1 + r.1 :=
      (congrArg (fun k ↦ (c k).1) (Fin.ext rfl)).trans (hc1_val ⟨r.1, hrL⟩)
    have hc1_0 : (c₁ ⟨0, hL_ge⟩).1 = (c ⟨0, hmpos⟩).1 := rfl
    have hc1_last : (c₁ ⟨L - 1, by omega⟩).1 = (c ⟨0, hmpos⟩).1 + (L - 1) :=
      hc1_val ⟨L - 1, by omega⟩
    by_cases h0 : (c ⟨0, hmpos⟩).1 = 0 <;> by_cases hn : (c₁ ⟨L - 1, by omega⟩).1 + 1 = n
    · have hL_eq_m : L = m := by
        by_contra hlt
        have hgap := hgap_L (by omega : L < m)
        have hcL := (c ⟨L, by omega⟩).isLt
        change (c₁ ⟨L - 1, by omega⟩).1 + 1 < (c ⟨L, by omega⟩).1 at hgap; omega
      omega
    · simp only [hc1_0, h0, ↓reduceIte, hn]
      rcases lt_or_eq_of_le hL_le with hLm | rfl
      · let g : Fin n := ⟨L, by have := (c ⟨L, hLm⟩).isLt; omega⟩
        have hnotL : g ∉ I := fun hm ↦ by
          obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
          have hval : (c r).1 = L := congrArg Fin.val hr
          by_cases hrL : r.1 < L
          · have := hc_eq_val r hrL; omega
          · have hlt := Fin.le_def.mp (hc_mono.monotone
              (Fin.le_def.mpr (by dsimp; omega) : ⟨L, hLm⟩ ≤ r))
            have hgap := hgap_L hLm
            have hc1L := hc1_last
            dsimp only [c₁] at hc1L; rw [h0, zero_add] at hc1L; omega
        have hfilt_eq (j : Fin n) (hj : j ∉ I) : I.filter (j < ·) = I₂.filter (j < ·) := by
          have hj_ge : L ≤ j.1 := by
            by_contra hlt
            have hjL : j.1 < L := Nat.lt_of_not_le hlt
            have h1 := hc1_val ⟨j.1, hjL⟩; dsimp only at h1; rw [h0, zero_add] at h1
            exact hj (Finset.mem_image.mpr ⟨⟨j.1, Nat.lt_of_lt_of_le hjL hL_le⟩, Finset.mem_univ _,
              Fin.ext h1⟩)
          ext y; simp only [hI_union, Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨hy, hjy⟩ ↦ ⟨hy.elim (fun hy1 ↦ ?_) id, hjy⟩,
            fun ⟨hy, hjy⟩ ↦ ⟨Or.inr hy, hjy⟩⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
          have hi : (c₁ i).1 = i.1 := by have h1 := hc1_eq i; rw [h0, zero_add] at h1; exact h1
          have hlt : j.1 < (c₁ i).1 := hjy; omega
        have hI2_lt (j : Fin n) (hj : j.1 < L + 1) : (I₂.filter (j < ·)).card = m - L := by
          rw [Finset.filter_true_of_mem fun y hy ↦ by
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
            have hle := Fin.le_def.mp (hc_mono.monotone
              (Fin.le_def.mpr (by dsimp [c₂]; omega) : ⟨L, hLm⟩ ≤ ⟨L + r.1, by omega⟩))
            have hgap := hgap_L hLm
            have hc1L := hc1_last; dsimp only [c₁] at hc1L; rw [h0, zero_add] at hc1L
            exact Fin.lt_def.mpr (by dsimp [c₂] at hle ⊢; omega), hI2_card]
        have hg_eq : GaleEvenness m n I ↔ GaleEvenness (m - L) n I₂ := by
          simp only [galeEvenness_iff, hI_card, hI2_card, true_and]
          refine ⟨fun h j₁ hj₁ j₂ hj₂ ↦ ?_, fun h j₁ hj₁ j₂ hj₂ ↦ ?_⟩
          · have hj' (j : Fin n) (hj : j ∉ I₂) :
                Even (I₂.filter (j < ·)).card ↔ Even (I₂.filter (g < ·)).card := by
              by_cases hjL : j.1 < L
              · rw [hI2_lt j (by omega), hI2_lt g (by simp [g])]
              · have hjI : j ∉ I := by
                  rw [hI_union, Finset.mem_union, not_or]; refine ⟨fun hy ↦ ?_, hj⟩
                  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
                  have hi := hc1_eq i; rw [h0, zero_add] at hi; have := i.isLt; omega
                rw [← hfilt_eq j hjI, ← hfilt_eq g hnotL]; exact h j hjI g hnotL
            exact (hj' j₁ hj₁).trans (hj' j₂ hj₂).symm
          · rw [hfilt_eq j₁ hj₁, hfilt_eq j₂ hj₂]
            exact h j₁ (fun hm ↦ hj₁ (hI_union ▸ Finset.mem_union_right _ hm))
              j₂ (fun hm ↦ hj₂ (hI_union ▸ Finset.mem_union_right _ hm))
        by_cases hG2 : GaleEvenness (m - L) n I₂
        · have hG : GaleEvenness m n I := hg_eq.mpr hG2
          rw [ite_eq_left hG2, ite_eq_left hG]
          have hgI2 : g ∉ I₂ := fun h ↦ hnotL (hI_union ▸ Finset.mem_union_right _ h)
          have hpar_eq : Even (galeParity n I) ↔ Even (galeParity n I₂) := by
            rw [even_galeParity_iff hG hnotL, even_galeParity_iff hG2 hgI2, hfilt_eq g hnotL]
          rw [← pow_add, ← add_assoc, Nat.add_sub_of_le hL_le]
          exact neg_one_pow_eq_of_even_iff_gb
            ((Nat.even_add.trans (by rw [hpar_eq])).trans Nat.even_add.symm)
        · have hG : ¬ GaleEvenness m n I := fun h ↦ hG2 (hg_eq.mp h)
          rw [ite_eq_right hG2, ite_eq_right hG, mul_zero]
      · have hI2_empty : I₂ = ∅ := by ext y; simp [I₂]
        have hc2_sum : (if GaleEvenness (L - L) n I₂ then
            (-1 : ℝ) ^ (L - L + galeParity n I₂) else 0) = 1 := by
          have hg0 : GaleEvenness 0 n (∅ : Finset (Fin n)) :=
            galeEvenness_iff.mpr ⟨rfl, fun _ _ _ _ ↦ Iff.rfl⟩
          have hp0 : Even (galeParity n (∅ : Finset (Fin n))) := by
            dsimp [galeParity]; split_ifs <;> simp
          simp [hI2_empty, hg0, hp0.neg_one_pow]
        have hm_not : (⟨L, by omega⟩ : Fin n) ∉ I := fun hm ↦ by
          obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
          have h1 := hc_eq_val r r.isLt; rw [h0, zero_add] at h1
          have h2 : (c r).1 = L := congrArg Fin.val hr
          have h3 := r.isLt; omega
        have hI_ge : GaleEvenness L n I := galeEvenness_iff.mpr ⟨hI_card, fun j₁ hj₁ j₂ hj₂ ↦ by
          have hge (j : Fin n) (hj : j ∉ I) : I.filter (j < ·) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
              obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
              have hr : (c r).1 = r.1 := by
                have h1 := hc_eq_val r r.isLt; rw [h0, zero_add] at h1; exact h1
              by_contra hlt
              have hjn : j.1 < L := lt_trans (Fin.lt_def.mp hlt) (by rw [hr]; exact r.isLt)
              have h1 := hc1_val ⟨j.1, hjn⟩; dsimp only at h1; rw [h0, zero_add] at h1
              exact hj (Finset.mem_image.mpr ⟨⟨j.1, hjn⟩, Finset.mem_univ _, Fin.ext h1⟩)
          simp [hge j₁ hj₁, hge j₂ hj₂]⟩
        have hparI : Even (galeParity n I) := by
          rw [even_galeParity_iff hI_ge hm_not]
          rw [Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
            have := hc_eq_val r r.isLt; rw [h0, zero_add] at this
            exact not_lt.mpr (Fin.le_def.mpr (by dsimp; omega))]
          simp
        rw [hc2_sum, mul_one, ite_eq_left hI_ge]
        exact neg_one_pow_eq_of_even_iff_gb (by dsimp only [I] at hparI; simp [Nat.even_add, hparI])
    · simp only [hc1_0, h0, ↓reduceIte, hn]
      have hL_eq_m : L = m := by
        by_contra hlt
        have hgap := hgap_L (by omega : L < m)
        have hcL := (c ⟨L, by omega⟩).isLt
        change (c₁ ⟨L - 1, by omega⟩).1 + 1 < (c ⟨L, by omega⟩).1 at hgap; omega
      subst hL_eq_m
      have hI2_empty : I₂ = ∅ := by ext y; simp [I₂]
      have hc2_sum : (if GaleEvenness (L - L) n I₂ then
          (-1 : ℝ) ^ (L - L + galeParity n I₂) else 0) = 1 := by
        have hg0 : GaleEvenness 0 n (∅ : Finset (Fin n)) :=
          galeEvenness_iff.mpr ⟨rfl, fun _ _ _ _ ↦ Iff.rfl⟩
        have hp0 : Even (galeParity n (∅ : Finset (Fin n))) := by
          dsimp [galeParity]; split_ifs <;> simp
        simp [hI2_empty, hg0, hp0.neg_one_pow]
      have hz0 : (⟨0, by omega⟩ : Fin n) ∉ I := fun hm ↦ by
        obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
        have h1 : (c r).1 = 0 := congrArg Fin.val hr
        have h2 := hc_eq_val r r.isLt
        have h3 := h0; omega
      have hlt_all (j : Fin n) (hj : j ∉ I) : I.filter (j < ·) = I :=
        Finset.filter_true_of_mem fun y hy ↦ by
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
          have h1 := hc_eq_val r r.isLt; by_contra hle
          have hle' : (c r).1 ≤ j.1 := not_lt.mp hle
          have hr_ge : j.1 - (c ⟨0, hmpos⟩).1 < L := by
            dsimp only [c₁] at hn; have := hc1_last; dsimp only [c₁] at this
            have hjn := j.isLt; omega
          have h2 := hc1_val ⟨j.1 - (c ⟨0, hmpos⟩).1, hr_ge⟩; dsimp only at h2
          exact hj (Finset.mem_image.mpr ⟨⟨j.1 - (c ⟨0, hmpos⟩).1, hr_ge⟩, Finset.mem_univ _,
            Fin.ext (by omega)⟩)
      have hI_ge : GaleEvenness L n I := galeEvenness_iff.mpr ⟨hI_card, fun j₁ hj₁ j₂ hj₂ ↦ by
        rw [hlt_all j₁ hj₁, hlt_all j₂ hj₂]⟩
      have hparI : Even (galeParity n I) ↔ Even L := by
        rw [even_galeParity_iff hI_ge hz0, hlt_all _ hz0, hI_card]
      rw [hc2_sum, one_mul, ite_eq_left hI_ge]
      exact (Nat.even_add.mpr hparI.symm).neg_one_pow.symm
    · simp only [hc1_0, h0, ↓reduceIte, hn]
      rcases lt_or_eq_of_le hL_le with hLm | rfl
      · let g₀ : Fin n := ⟨(c ⟨0, hmpos⟩).1 - 1, by omega⟩
        let g₁ : Fin n := ⟨(c₁ ⟨L - 1, by omega⟩).1 + 1, by omega⟩
        have hg0 : g₀ ∉ I := fun hm ↦ by
          obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
          have h1 := congrArg Fin.val hr
          have h2 := Fin.le_def.mp
            (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le r.1) : ⟨0, hmpos⟩ ≤ r))
          have h3 : 0 < (c ⟨0, hmpos⟩).1 := Nat.pos_of_ne_zero h0
          dsimp only [g₀] at h1; omega
        have hg1 : g₁ ∉ I := fun hm ↦ by
          obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
          have hval : (c r).1 = g₁.1 := congrArg Fin.val hr
          by_cases hrL : r.1 < L
          · have := hc_eq_val r hrL; have := hc1_last; dsimp only [c₁, g₁] at *; omega
          · have hlt := Fin.le_def.mp (hc_mono.monotone
              (Fin.le_def.mpr (by dsimp; omega) : ⟨L, hLm⟩ ≤ r))
            have hgap := hgap_L hLm
            dsimp only [c₁, g₁] at *; omega
        have hg0_card : (I.filter (g₀ < ·)).card = m := by
          rw [Finset.filter_true_of_mem fun y hy ↦ by
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
            have hle := Fin.le_def.mp
              (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le r.1) : ⟨0, hmpos⟩ ≤ r))
            have h3 : 0 < (c ⟨0, hmpos⟩).1 := Nat.pos_of_ne_zero h0
            exact Fin.lt_def.mpr (by dsimp [g₀]; omega), hI_card]
        have hg1_filt : I.filter (g₁ < ·) = I₂ := by
          ext y; simp only [hI_union, Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨hy, hgy⟩ ↦ hy.elim (fun hy1 ↦ ?_) id, fun hy ↦ ⟨Or.inr hy, ?_⟩⟩
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
            have h1 := hc1_eq i; have h2 := hc1_last; have h4 := i.isLt
            have h3 : (c₁ ⟨L - 1, by omega⟩).1 + 1 < (c₁ i).1 := hgy
            omega
          · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
            have hgap := hgap_L hLm
            have hle := Fin.le_def.mp (hc_mono.monotone
              (Fin.le_def.mpr (by dsimp; omega) : ⟨L, hLm⟩ ≤ ⟨L + r.1, by omega⟩))
            dsimp only [c₁, c₂, g₁] at *; exact Fin.lt_def.mpr (by dsimp; omega)
        have hg1_card : (I.filter (g₁ < ·)).card = m - L := by rw [hg1_filt, hI2_card]
        have hI2_lt (j : Fin n) (hj : j.1 ≤ (c₁ ⟨L - 1, by omega⟩).1 + 1) :
            (I₂.filter (j < ·)).card = m - L := by
          rw [Finset.filter_true_of_mem fun y hy ↦ by
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
            have hgap := hgap_L hLm
            have hle := Fin.le_def.mp (hc_mono.monotone
              (Fin.le_def.mpr (by dsimp; omega) : ⟨L, hLm⟩ ≤ ⟨L + r.1, by omega⟩))
            dsimp only [c₁] at hj
            exact Fin.lt_def.mpr (by dsimp [c₂]; omega), hI2_card]
        have hfilt_gt (j : Fin n) (hj : (c₁ ⟨L - 1, by omega⟩).1 + 1 ≤ j.1) :
            I.filter (j < ·) = I₂.filter (j < ·) := by
          ext y; simp only [hI_union, Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨hy, hjy⟩ ↦ ⟨hy.elim (fun hy1 ↦ ?_) id, hjy⟩,
            fun ⟨hy, hjy⟩ ↦ ⟨Or.inr hy, hjy⟩⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
          have := hc1_eq i; have := hc1_last; have := i.isLt; dsimp only [c₁] at *; omega
        have hfilt_lt (j : Fin n) (hj : j ∉ I) (hjlt : j.1 ≤ (c₁ ⟨L - 1, by omega⟩).1 + 1) :
            j.1 < (c ⟨0, hmpos⟩).1 ∨ j = g₁ := by
          by_cases hlt0 : j.1 < (c ⟨0, hmpos⟩).1
          · exact Or.inl hlt0
          · by_cases hlt1 : j.1 ≤ (c₁ ⟨L - 1, by omega⟩).1
            · exfalso; apply hj
              have hj_sub : j.1 - (c ⟨0, hmpos⟩).1 < L := by
                dsimp only [c₁] at hlt1; have := hc1_last; dsimp only [c₁] at this; omega
              have h1 := hc1_val ⟨j.1 - (c ⟨0, hmpos⟩).1, hj_sub⟩; dsimp only at h1
              exact Finset.mem_image.mpr ⟨⟨j.1 - (c ⟨0, hmpos⟩).1, Nat.lt_of_lt_of_le hj_sub hL_le⟩,
                Finset.mem_univ _, Fin.ext (by omega)⟩
            · exact Or.inr (Fin.ext (by dsimp [g₁]; omega))
        have hg_equiv : GaleEvenness m n I ↔ Even L ∧ GaleEvenness (m - L) n I₂ := by
          refine ⟨fun hG ↦ ?_,
            fun ⟨hEL, hG2⟩ ↦ galeEvenness_iff.mpr ⟨hI_card, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩⟩
          · have hEL : Even L := by
              have hpe := (galeEvenness_iff.mp hG).2 g₀ hg0 g₁ hg1
              rw [hg0_card, hg1_card] at hpe
              simp only [Nat.even_iff] at hpe ⊢; omega
            refine ⟨hEL, galeEvenness_iff.mpr ⟨hI2_card, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩⟩
            have hj' (j : Fin n) (hj : j ∉ I₂) :
                Even (I₂.filter (j < ·)).card ↔ Even (I₂.filter (g₁ < ·)).card := by
              by_cases hle : j.1 ≤ (c₁ ⟨L - 1, by omega⟩).1 + 1
              · rw [hI2_lt j hle, hI2_lt g₁ le_rfl]
              · have hjI : j ∉ I := by
                  rw [hI_union, Finset.mem_union, not_or]; refine ⟨fun hy ↦ ?_, hj⟩
                  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
                  have := hc1_eq i; have := hc1_last; have := i.isLt
                  dsimp only [c₁] at *; omega
                rw [← hfilt_gt j (by omega), ← hfilt_gt g₁ le_rfl]
                exact (galeEvenness_iff.mp hG).2 j hjI g₁ hg1
            exact (hj' j₁ hj₁).trans (hj' j₂ hj₂).symm
          · have hj' (j : Fin n) (hj : j ∉ I) :
                Even (I.filter (j < ·)).card ↔ Even (I₂.filter (g₁ < ·)).card := by
              by_cases hle : j.1 ≤ (c₁ ⟨L - 1, by omega⟩).1 + 1
              · rcases hfilt_lt j hj hle with hj0 | rfl
                · have hfeq : (I.filter (j < ·)).card = m := by
                    rw [Finset.filter_true_of_mem fun y hy ↦ by
                      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
                      have hle' := Fin.le_def.mp
                        (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le r.1) : ⟨0, hmpos⟩ ≤ r))
                      exact Fin.lt_def.mpr (lt_of_lt_of_le hj0 hle'), hI_card]
                  rw [hfeq, hI2_lt g₁ le_rfl]
                  have hsub := Nat.even_sub hL_le
                  simp only [hEL, iff_true] at hsub; exact hsub.symm
                · rw [hg1_card, hI2_lt g₁ le_rfl]
              · have hjI2 : j ∉ I₂ := fun hm ↦ hj (hI_union ▸ Finset.mem_union_right _ hm)
                have hg1_I2 : g₁ ∉ I₂ := fun hm ↦ hg1 (hI_union ▸ Finset.mem_union_right _ hm)
                rw [hfilt_gt j (by omega)]
                exact (galeEvenness_iff.mp hG2).2 j hjI2 g₁ hg1_I2
            exact (hj' j₁ hj₁).trans (hj' j₂ hj₂).symm
        by_cases hEL : Even L
        · by_cases hG2 : GaleEvenness (m - L) n I₂
          · have hG : GaleEvenness m n I := hg_equiv.mpr ⟨hEL, hG2⟩
            have hg1_I2 : g₁ ∉ I₂ := fun hm ↦ hg1 (hI_union ▸ Finset.mem_union_right _ hm)
            have hpar : Even (galeParity n I) ↔ Even (galeParity n I₂) := by
              rw [even_galeParity_iff hG hg1, even_galeParity_iff hG2 hg1_I2, hg1_filt,
                show I₂.filter (g₁ < ·) = I₂ from Finset.filter_true_of_mem fun y hy ↦ by
                  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
                  have := hgap_L hLm
                  have := Fin.le_def.mp (hc_mono.monotone
                    (Fin.le_def.mpr (by dsimp; omega) : ⟨L, hLm⟩ ≤ ⟨L + r.1, by omega⟩))
                  dsimp only [g₁, c₁, c₂] at *; exact Fin.lt_def.mpr (by dsimp; omega)]
            rw [ite_eq_left hEL, ite_eq_left hG2, ite_eq_left hG, one_mul]
            have hm_ev : Even m ↔ Even (m - L) := by
              have hsub := Nat.even_sub hL_le
              simp only [hEL, iff_true] at hsub; exact hsub.symm
            exact neg_one_pow_eq_of_even_iff_gb
              ((Nat.even_add.trans (iff_congr hm_ev.symm hpar.symm)).trans Nat.even_add.symm)
          · have hG : ¬ GaleEvenness m n I := fun h ↦ hG2 (hg_equiv.mp h).2
            rw [ite_eq_left hEL, ite_eq_right hG2, ite_eq_right hG, one_mul]
        · have hG : ¬ GaleEvenness m n I := fun h ↦ hEL (hg_equiv.mp h).1
          rw [ite_eq_right hEL, ite_eq_right hG, zero_mul]
      · have hI2_empty : I₂ = ∅ := by ext y; simp [I₂]
        have hc2_sum : (if GaleEvenness (L - L) n I₂ then
            (-1 : ℝ) ^ (L - L + galeParity n I₂) else 0) = 1 := by
          have hg0 : GaleEvenness 0 n (∅ : Finset (Fin n)) :=
            galeEvenness_iff.mpr ⟨rfl, fun _ _ _ _ ↦ Iff.rfl⟩
          have hp0 : Even (galeParity n (∅ : Finset (Fin n))) := by
            dsimp [galeParity]; split_ifs <;> simp
          simp [hI2_empty, hg0, hp0.neg_one_pow]
        let g₀ : Fin n := ⟨0, by omega⟩; let g₁ : Fin n := ⟨n - 1, by omega⟩
        have hg0 : g₀ ∉ I := fun hm ↦ by
          obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
          have h1 := congrArg Fin.val hr; have h2 := hc_eq_val r r.isLt
          have h3 := h0; dsimp only [g₀] at h1; omega
        have hg1 : g₁ ∉ I := fun hm ↦ by
          obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hm
          have hval : (c r).1 = n - 1 := congrArg Fin.val hr
          have := hc_eq_val r r.isLt; have := hc1_last; dsimp only [c₁] at *; have := r.isLt
          omega
        have hg0_card : (I.filter (g₀ < ·)).card = L := by
          rw [Finset.filter_true_of_mem fun y hy ↦ by
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
            have := hc_eq_val r r.isLt; exact Fin.lt_def.mpr (by dsimp [g₀]; omega), hI_card]
        have hg1_card : (I.filter (g₁ < ·)).card = 0 := by
          rw [Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
            obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
            exact not_lt.mpr (Fin.le_def.mpr (by dsimp [g₁]; omega)), Finset.card_empty]
        have hg_iff : GaleEvenness L n I ↔ Even L := by
          refine ⟨fun hG ↦ ?_, fun hEL ↦ galeEvenness_iff.mpr ⟨hI_card, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩⟩
          · have hpe := (galeEvenness_iff.mp hG).2 g₀ hg0 g₁ hg1
            rw [hg0_card, hg1_card] at hpe; exact hpe.mpr Even.zero
          · have hj' (j : Fin n) (hj : j ∉ I) : Even (I.filter (j < ·)).card := by
              by_cases hjlt : j.1 < (c ⟨0, hmpos⟩).1
              · rw [Finset.filter_true_of_mem fun y hy ↦ by
                  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
                  have hle' := Fin.le_def.mp
                    (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le r.1) : ⟨0, hL_ge⟩ ≤ r))
                  exact Fin.lt_def.mpr (lt_of_lt_of_le hjlt hle'), hI_card]
                exact hEL
              · rw [Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
                  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
                  by_contra hlt
                  have hlt' : j.1 < (c r).1 := hlt
                  have h1 := hc_eq_val r r.isLt; have := r.isLt
                  have hsub : j.1 - (c ⟨0, hmpos⟩).1 < L := by omega
                  have h2 := hc1_val ⟨j.1 - (c ⟨0, hmpos⟩).1, hsub⟩; dsimp only at h2
                  exact hj (Finset.mem_image.mpr ⟨⟨j.1 - (c ⟨0, hmpos⟩).1, hsub⟩,
                    Finset.mem_univ _, Fin.ext (by omega)⟩),
                  Finset.card_empty]
                exact Even.zero
            exact iff_of_true (hj' j₁ hj₁) (hj' j₂ hj₂)
        rw [hc2_sum, mul_one]
        by_cases hEL : Even L
        · have hG : GaleEvenness L n I := hg_iff.mpr hEL
          have hpar : Even (galeParity n I) := by
            rw [even_galeParity_iff hG hg1, hg1_card]; exact Even.zero
          rw [ite_eq_left hEL, ite_eq_left hG]; exact (hEL.add hpar).neg_one_pow.symm
        · have hG : ¬ GaleEvenness L n I := fun h ↦ hEL (hg_iff.mp h)
          rw [ite_eq_right hEL, ite_eq_right hG]

private def idxOfInc {d n : ℕ} (hdn : d + 1 ≤ n) (f : Fin d ↪o Fin (n - 1)) (ε : Fin d → Bool)
    (r : Fin d) : Fin n :=
  ⟨(f r).1 + if ε r then 1 else 0, by
    have := (f r).isLt; have := hdn; cases ε r <;> dsimp <;> omega⟩

private lemma monotone_idxOfInc {d n : ℕ} (hdn : d + 1 ≤ n) (f : Fin d ↪o Fin (n - 1))
    (ε : Fin d → Bool) : Monotone (idxOfInc hdn f ε) := fun a b hab ↦ by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hf : (f a).1 + 1 ≤ (f b).1 := f.lt_iff_lt.mpr hlt
    change (f a).1 + (if ε a then 1 else 0) ≤ (f b).1 + (if ε b then 1 else 0)
    cases ε a <;> cases ε b <;> dsimp <;> omega

/-- **Gale-evenness boundary expansion of signed volume**: for all `d : ℕ` and `d + 1 ≤ n`,
`plSig hn x (signedVolWord d).ofShuffle` equals the signed sum of `d × d` determinants over
`I : galeBoundaryFacets d n`. -/
theorem plSig_signedVolWord_eq_sum_galeEvenness {d n : ℕ} (hdn : d + 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle =
      ∑ I : galeBoundaryFacets d n,
        (-1 : ℝ) ^ (d + galeParity n I.1) *
          (Matrix.of fun i j : Fin d ↦
            x (I.1.orderEmbOfFin (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp I.2)).1 j)
              i).det := by
  classical
  rw [plSig_signedVolWord_eq_sum_increments d (by omega : 1 ≤ n) x]
  have hdet (f : Fin d ↪o Fin (n - 1)) :
      (Matrix.of fun i j : Fin d ↦ (x ⟨(f j).1 + 1, by omega⟩ - x ⟨(f j).1, by omega⟩) i).det =
        ∑ ε : Fin d → Bool, (∏ r : Fin d, if ε r then (1 : ℝ) else -1) *
          (Matrix.of fun i j : Fin d ↦ x (idxOfInc hdn f ε j) i).det := by
    have hrow : (Matrix.of fun i j : Fin d ↦
          (x ⟨(f j).1 + 1, by omega⟩ - x ⟨(f j).1, by omega⟩) i).det =
        Matrix.detRowAlternating.toMultilinearMap fun j : Fin d ↦
          ∑ b : Bool, (if b then (1 : ℝ) else -1) •
            fun i : Fin d ↦ x ⟨(f j).1 + if b then 1 else 0, by
              have := (f j).isLt; have := hdn; cases b <;> dsimp <;> omega⟩ i := by
      rw [← Matrix.det_transpose]
      change Matrix.detRowAlternating.toMultilinearMap _ = _
      congr 1; ext j i
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, one_smul, neg_one_smul, Pi.add_apply,
        Pi.neg_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.sub_apply]
      ring
    rw [hrow, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]; congr 1; rw [← Matrix.det_transpose]; rfl
  simp_rw [hdet]
  rw [← Fintype.sum_prod_type']
  let S_good : Finset ((Fin d ↪o Fin (n - 1)) × (Fin d → Bool)) :=
    Finset.univ.filter fun p ↦ StrictMono (idxOfInc hdn p.1 p.2)
  have hfilt : ∑ p : (Fin d ↪o Fin (n - 1)) × (Fin d → Bool),
        (∏ r : Fin d, if p.2 r then (1 : ℝ) else -1) *
          (Matrix.of fun i j : Fin d ↦ x (idxOfInc hdn p.1 p.2 j) i).det =
      ∑ p ∈ S_good, (∏ r : Fin d, if p.2 r then (1 : ℝ) else -1) *
        (Matrix.of fun i j : Fin d ↦ x (idxOfInc hdn p.1 p.2 j) i).det := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : (Fin d ↪o Fin (n - 1)) × (Fin d → Bool) ↦ StrictMono (idxOfInc hdn p.1 p.2))]
    have hzero : ∑ p ∈ Finset.univ.filter
          (fun p : (Fin d ↪o Fin (n - 1)) × (Fin d → Bool) ↦ ¬ StrictMono (idxOfInc hdn p.1 p.2)),
        (∏ r : Fin d, if p.2 r then (1 : ℝ) else -1) *
          (Matrix.of fun i j : Fin d ↦ x (idxOfInc hdn p.1 p.2 j) i).det = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have hnot : ¬ StrictMono (idxOfInc hdn p.1 p.2) := hp.2
      have hcol : ∃ a b : Fin d, a ≠ b ∧ idxOfInc hdn p.1 p.2 a = idxOfInc hdn p.1 p.2 b := by
        by_contra hnone; push Not at hnone
        exact hnot fun a b hab ↦ lt_of_le_of_ne (monotone_idxOfInc hdn p.1 p.2 hab.le)
          (hnone a b hab.ne)
      obtain ⟨a, b, hab, heq⟩ := hcol
      have hdz : (Matrix.of fun i j : Fin d ↦ x (idxOfInc hdn p.1 p.2 j) i).det = 0 :=
        Matrix.det_zero_of_column_eq hab fun i ↦ by simp [heq]
      rw [hdz, mul_zero]
    rw [hzero, add_zero]
  rw [hfilt]
  let φ (p : (Fin d ↪o Fin (n - 1)) × (Fin d → Bool)) : Fin d ↪o Fin n :=
    if h : StrictMono (idxOfInc hdn p.1 p.2) then
      OrderEmbedding.ofStrictMono (idxOfInc hdn p.1 p.2) h
    else OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.1, by omega⟩) fun _ _ h ↦ h
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := (Finset.univ : Finset (Fin d ↪o Fin n)))
    fun _ _ ↦ Finset.mem_univ _]
  have hc_sum (c : Fin d ↪o Fin n) :
      ∑ p ∈ S_good.filter (fun p ↦ φ p = c),
          (∏ r : Fin d, if p.2 r then (1 : ℝ) else -1) *
            (Matrix.of fun i j : Fin d ↦ x (idxOfInc hdn p.1 p.2 j) i).det =
        (∑ I : galeBoundaryFacets d n,
          if Finset.univ.image c = I.1 then (-1 : ℝ) ^ (d + galeParity n I.1) else 0) *
            (Matrix.of fun i j : Fin d ↦ x (c j) i).det := by
    let fOf (ε : Fin d → Bool) : Fin d ↪o Fin (n - 1) :=
      if h : ValidEps ⇑c ε then OrderEmbedding.ofStrictMono
        (fun r ↦ (⟨(c r).1 - if ε r then 1 else 0, by
          have := (c r).isLt; have := hdn
          cases hε : ε r
          · have hlt := h.2.1 r hε; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have hlt := h.1 r hε; simp only [↓reduceIte]; omega⟩ : Fin (n - 1))) fun a b hab ↦ by
          have hc_lt : (c a).1 < (c b).1 := c.lt_iff_lt.mpr hab
          by_cases hadj : (c a).1 + 1 = (c b).1
          · have hb_val : b.1 = a.1 + 1 := by
              by_contra hne
              have ha1 : a.1 + 1 < b.1 := by omega
              have := c.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self a.1) :
                a < ⟨a.1 + 1, by omega⟩)
              have := c.lt_iff_lt.mpr (Fin.lt_def.mpr ha1 : ⟨a.1 + 1, by omega⟩ < b)
              omega
            have hcr_adj : (c ⟨a.1 + 1, by omega⟩).1 = (c a).1 + 1 := by
              rw [show (⟨a.1 + 1, by omega⟩ : Fin d) = b from Fin.ext hb_val.symm]; exact hadj.symm
            have hbad := h.2.2 a (by omega) hcr_adj
            cases ha_b : ε a <;> cases hb_b : ε b
            · refine Fin.lt_def.mpr ?_
              dsimp only; simp only [ha_b, hb_b, Bool.false_eq_true, ↓reduceIte]; omega
            · have hb_eq : (⟨a.1 + 1, by omega⟩ : Fin d) = b := Fin.ext hb_val.symm
              have hb_true : ε ⟨a.1 + 1, by omega⟩ = true := by rw [hb_eq]; exact hb_b
              exact absurd ⟨ha_b, hb_true⟩ hbad
            · have := h.1 a ha_b
              refine Fin.lt_def.mpr ?_
              dsimp only; simp only [ha_b, hb_b, Bool.false_eq_true, ↓reduceIte]; omega
            · have := h.1 a ha_b
              refine Fin.lt_def.mpr ?_
              dsimp only; simp only [ha_b, hb_b, ↓reduceIte]; omega
          · refine Fin.lt_def.mpr ?_
            cases ha_b : ε a <;> cases hb_b : ε b <;>
              (dsimp only; simp only [ha_b, hb_b, Bool.false_eq_true, ↓reduceIte]; omega)
      else OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.1, by omega⟩) fun _ _ h ↦ h
    have hidx_fOf (ε : Fin d → Bool) (hve : ValidEps ⇑c ε) (r : Fin d) :
        idxOfInc hdn (fOf ε) ε r = c r := by
      refine Fin.ext ?_
      change ((fOf ε) r).1 + (if ε r then 1 else 0) = (c r).1
      have hf : ((fOf ε) r).1 = (c r).1 - if ε r then 1 else 0 := by
        dsimp only [fOf]; rw [dite_eq_left hve]; rfl
      rw [hf]; cases hε : ε r
      · simp
      · have := hve.1 r hε; simp; omega
    have hfib : S_good.filter (fun p ↦ φ p = c) =
        (Finset.univ.filter (ValidEps ⇑c)).image fun ε ↦ (fOf ε, ε) := by
      ext ⟨f, ε⟩
      simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hsm, hφ⟩
        have hidx : ∀ r, idxOfInc hdn f ε r = c r := fun r ↦ by
          have h1 : φ (f, ε) r = c r := congrFun (congrArg (fun g : Fin d ↪o Fin n ↦ ⇑g) hφ) r
          simpa [φ, hsm] using h1
        have hve : ValidEps ⇑c ε := by
          refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr hcr ↦ ?_⟩
          · have h1 := congrArg Fin.val (hidx r)
            simp only [idxOfInc, hr, ↓reduceIte] at h1; omega
          · have h1 := congrArg Fin.val (hidx r); have hf := (f r).isLt
            simp only [idxOfInc, hr, Bool.false_eq_true, ↓reduceIte] at h1; omega
          · rintro ⟨h1, h2⟩
            have ha := congrArg Fin.val (hidx r)
            have hb := congrArg Fin.val (hidx ⟨r.1 + 1, hr⟩)
            simp only [idxOfInc, h1, h2, Bool.false_eq_true, ↓reduceIte] at ha hb
            have hf_lt : (f r).1 < (f ⟨r.1 + 1, hr⟩).1 :=
              f.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self r.1))
            omega
        refine ⟨ε, hve, Prod.ext ?_ rfl⟩
        dsimp only [fOf]; rw [dite_eq_left hve]; ext r
        have h1 := congrArg Fin.val (hidx r); simp only [idxOfInc] at h1
        change (c r).1 - (if ε r then 1 else 0) = (f r).1
        cases hε : ε r <;> simp [hε] at h1 ⊢ <;> omega
      · rintro ⟨ε', hve, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hsm : StrictMono (idxOfInc hdn (fOf ε') ε') := fun a b hab ↦ by
          rw [hidx_fOf ε' hve a, hidx_fOf ε' hve b]; exact c.lt_iff_lt.mpr hab
        refine ⟨hsm, ?_⟩
        dsimp only [φ]; rw [dite_eq_left hsm]; ext r
        exact congrArg Fin.val (hidx_fOf ε' hve r)
    rw [hfib, Finset.sum_image fun a _ b _ h ↦ (Prod.mk.inj h).2]
    have hterm : ∀ ε ∈ Finset.univ.filter (ValidEps ⇑c),
        (∏ r : Fin d, if ε r then (1 : ℝ) else -1) *
          (Matrix.of fun i j : Fin d ↦ x (idxOfInc hdn (fOf ε) ε j) i).det =
        (∏ r : Fin d, if ε r then (1 : ℝ) else -1) *
          (Matrix.of fun i j : Fin d ↦ x (c j) i).det := fun ε hε ↦ by
      have hve := (Finset.mem_filter.mp hε).2
      congr 2; ext i j; simp only [Matrix.of_apply, hidx_fOf ε hve j]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    change validEpsSum ⇑c * _ = _
    rw [validEpsSum_eq n d hdn c c.strictMono]
  simp_rw [hc_sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hIcard : I.1.card = d := (galeEvenness_iff.mp (mem_galeBoundaryFacets_iff.mp I.2)).1
  let c₀ : Fin d ↪o Fin n := I.1.orderEmbOfFin hIcard
  have hc₀_img : Finset.univ.image c₀ = I.1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.orderEmbOfFin_mem I.1 hIcard k
    · rw [Finset.card_image_of_injective _ c₀.injective, Finset.card_univ, Fintype.card_fin,
        hIcard]
  rw [Finset.sum_eq_single c₀ (fun c _ hne ↦ ite_eq_right fun (himg : Finset.univ.image c = I.1) ↦
    hne (RelEmbedding.ext fun j ↦ congrFun (Finset.orderEmbOfFin_unique hIcard
      (fun k ↦ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) c.strictMono) j))
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left hc₀_img]

end Papers.arxiv_2412_11283
