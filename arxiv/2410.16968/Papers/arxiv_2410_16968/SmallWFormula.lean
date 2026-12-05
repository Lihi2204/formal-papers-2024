module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PrimitiveCount
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_16968.Defs
public import Papers.arxiv_2410_16968.GeneralCase
public import Papers.arxiv_2410_16968.MajorRuns

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Expected Density Formula and Fast Algorithm for Short Windows ($w \le k$)

Formalizes the closed-form expected density $\mathcal{DR}_\sigma(k, w)$ for $w \le k$ and its
$O(w \log w)$ (hence $O(w^2)$) algorithm independent of $\sigma$ and $k$, from Section 3 of Shay
Golan and Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968`, `CC BY 4.0`),
under standard Lean axioms.

## Main declarations

- `deviation`, `deviation_def`, `randDensity_eq_two_div_add_deviation`.
- `card_repSet_eq`.
- `sum_probGamechanger_repSet_eq`.
- `devFormula`, `devFormula_def`, `deviation_eq_devFormula`, `deviation_indep_k`.
- `randDensity_eq_smallW_formula`, `computePrimSieve`, `computePrimSieveOps`, `computeDevLinear`,
  `computeDevLinearOps`, `computeRandDensitySmallW`, `computeRandDensitySmallWOps`,
  `computeRandDensitySmallW_eq_randDensity`, `computeRandDensitySmallWOps_indep`,
  `computeRandDensitySmallWOps_le`, `computeRandDensitySmallWOps_isBigO_mul_log`,
  `computeRandDensitySmallWOps_isBigO_sq`, plus $(2, 2, 2)$ checks
  (`devFormula_two_two`, `randDensity_two_two_two`).

## Source correspondence

Corresponds to `arxiv.tex` (lines 292–384, `arXiv:2410.16968v1`):
`\label{e:R}`, and `\label{t:Rformula}`.

## Formalization Notes

None for this subsection.
-/

@[expose] public section

namespace Papers.arxiv_2410_16968

section DeviationAndDensitySplit

/-- For $w = 0$, no word contains two distinct $k$-mer positions, so `repSet σ k 0 = ∅`. -/
@[simp, grind =]
theorem repSet_zero (σ k : ℕ) : repSet σ k 0 = ∅ := by
  ext v; simp only [Finset.notMem_empty, iff_false]
  exact fun hv ↦ absurd (one_le_w_of_mem_repSet hv) (by omega)

/-- Deviation $\mathrm{dev}_\sigma(k, w)$ of the random minimizer order from $2 / (w + 1)$. -/
def deviation (σ k w : ℕ) : ℚ :=
  (∑ v ∈ repSet σ k w, probGamechanger σ k w v) -
    (2 / ((w : ℚ) + 1)) * ((repSet σ k w).card : ℚ)

/-- Definitional unfolding of `deviation`. -/
theorem deviation_def (σ k w : ℕ) :
    deviation σ k w = (∑ v ∈ repSet σ k w, probGamechanger σ k w v) -
      (2 / ((w : ℚ) + 1)) * ((repSet σ k w).card : ℚ) := rfl

/-- At $w = 0$, `deviation σ k 0 = 0`. -/
@[simp, grind =]
theorem deviation_zero (σ k : ℕ) : deviation σ k 0 = 0 := by simp [deviation_def]

/-- Baseline-plus-deviation decomposition of $\mathcal{DR}_\sigma(k, w)$ for $1 \le \sigma$,
$1 \le w$:
$\mathcal{DR}_\sigma(k, w) = \frac{2}{w + 1} + \frac{\mathrm{dev}_\sigma(k, w)}{\sigma^{w + k}}$. -/
theorem randDensity_eq_two_div_add_deviation {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) :
    randDensity σ k w = 2 / ((w : ℚ) + 1) + deviation σ k w / (σ : ℚ) ^ (w + k) := by
  have hsplit := (Finset.sum_add_sum_compl (repSet σ k w) (probGamechanger σ k w)).symm
  have hcompl_sum : ∑ v ∈ (repSet σ k w)ᶜ, probGamechanger σ k w v =
      (((repSet σ k w)ᶜ.card : ℕ) : ℚ) * (2 / ((w : ℚ) + 1)) := by
    rw [Finset.sum_congr rfl fun v hv ↦
      probGamechanger_eq_two_div_succ_of_notMem_repSet hw (Finset.mem_compl.mp hv),
      Finset.sum_const, nsmul_eq_mul]
  have hle_card : (repSet σ k w).card ≤ σ ^ (w + k) :=
    (Finset.card_le_univ _).trans_eq (card_wordLen σ (w + k))
  have hcompl_card :
      (((repSet σ k w)ᶜ.card : ℕ) : ℚ) = (σ : ℚ) ^ (w + k) - ((repSet σ k w).card : ℚ) := by
    rw [Finset.card_compl, card_wordLen, Nat.cast_sub hle_card, Nat.cast_pow]
  have hpow_ne : (σ : ℚ) ^ (w + k) ≠ 0 := pow_ne_zero _ (by positivity)
  have hw1_ne : (w : ℚ) + 1 ≠ 0 := by positivity
  rw [randDensity_eq_avg_probGamechanger, hsplit, hcompl_sum, hcompl_card, deviation_def]
  field_simp; ring

end DeviationAndDensitySplit

section PeriodicAndBoundaryHelpers

private def periodicPrefix {α : Type*} (u : List α) (hu : 0 < u.length) (m : ℕ) : List α :=
  List.ofFn fun i : Fin m ↦ u[(i.1 + (u.length - m % u.length)) % u.length]'(Nat.mod_lt _ hu)

private lemma length_periodicPrefix {α : Type*} (u : List α) (hu : 0 < u.length) (m : ℕ) :
    (periodicPrefix u hu m).length = m := by simp [periodicPrefix]

private lemma getElem_periodicPrefix_append {α : Type*} (u : List α) (hu : 0 < u.length) (m : ℕ)
    {i : ℕ} (hi : i < (periodicPrefix u hu m ++ u).length) :
    (periodicPrefix u hu m ++ u)[i] =
      u[(i + (u.length - m % u.length)) % u.length]'(Nat.mod_lt _ hu) := by
  have hlen := length_periodicPrefix u hu m
  by_cases him : i < m
  · rw [List.getElem_append_left (by omega)]; simp [periodicPrefix]
  · have hi_sub : i - m < u.length := by rw [List.length_append, hlen] at hi; omega
    rw [List.getElem_append_right (by omega)]; simp only [hlen]; congr 1
    have hmod_lt : m % u.length < u.length := Nat.mod_lt m hu
    have hmul : i + (u.length - m % u.length) = (i - m) + u.length * (m / u.length + 1) := by
      have hdiv := (Nat.div_add_mod m u.length).symm
      have : u.length * (m / u.length + 1) = u.length * (m / u.length) + u.length := by ring
      omega
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_sub]

private lemma hasBoundedPeriod_periodicPrefix_append {α : Type*} (u : List α) (hu : 0 < u.length)
    (m : ℕ) : List.HasBoundedPeriod (periodicPrefix u hu m ++ u) u.length := by
  have hlen : (periodicPrefix u hu m ++ u).length = m + u.length := by
    rw [List.length_append, length_periodicPrefix]
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hu, by omega, fun i hi ↦ ?_⟩
  rw [getElem_periodicPrefix_append u hu m (by omega), getElem_periodicPrefix_append u hu m hi]
  congr 1; rw [show i + u.length + (u.length - m % u.length) =
    (i + (u.length - m % u.length)) + u.length by omega, Nat.add_mod_right]

private lemma hasBoundedPeriod_periodicPrefix_append' {α : Type*} {u : List α} {p : ℕ}
    (hu : 0 < u.length) (hp : u.length = p) (m : ℕ) :
    List.HasBoundedPeriod (periodicPrefix u hu m ++ u) p :=
  hp ▸ hasBoundedPeriod_periodicPrefix_append u hu m

private lemma isPPeriodic_periodicPrefix_append {α : Type*} {u : List α} {p m : ℕ}
    (hu_prim : u.IsPrimitive) (hu_len : u.length = p) (hpm : p ≤ m) :
    List.IsPPeriodic
      (periodicPrefix u (hu_len ▸ List.length_pos_of_ne_nil hu_prim.1) m ++ u) p := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_prim.1
  set w := periodicPrefix u hu_pos m ++ u
  have hw_len : w.length = m + p := by rw [List.length_append, length_periodicPrefix, hu_len]
  have hper_p : List.HasBoundedPeriod w p := hasBoundedPeriod_periodicPrefix_append' hu_pos hu_len m
  refine ⟨?_, by omega⟩
  set g := w.minimalPeriod
  have hg_per : List.HasBoundedPeriod w g := List.hasBoundedPeriod_minimalPeriod ⟨p, hper_p⟩
  have hg_le : g ≤ p := List.minimalPeriod_le hper_p
  have hg_dvd : g ∣ p := List.minimalPeriod_dvd hper_p (by omega)
  have hu_per_g : List.HasBoundedPeriod u g :=
    hg_per.infix ⟨periodicPrefix u hu_pos m, [], by simp [w]⟩ (by omega)
  by_contra hne
  exact (List.isPrimitive_iff_forall_dvd_not_hasBoundedPeriod.mp hu_prim).2 g (hu_len ▸ hg_dvd)
    (by omega) hu_per_g

private def avoidHeadWords {σ : ℕ} (s : ℕ) (c : Fin σ) : Finset (WordLen σ s) :=
  Finset.univ.filter fun u ↦ ∀ h : 0 < s, u.1[0]'(by rw [u.2]; exact h) ≠ c

private def avoidLastWords {σ : ℕ} (l : ℕ) (c : Fin σ) : Finset (WordLen σ l) :=
  Finset.univ.filter fun u ↦ ∀ h : 0 < l, u.1[l - 1]'(by rw [u.2]; omega) ≠ c

private def cardAvoid (σ s : ℕ) : ℕ := if s = 0 then 1 else (σ - 1) * σ ^ (s - 1)

private lemma card_avoidHeadWords {σ : ℕ} (s : ℕ) (c : Fin σ) :
    (avoidHeadWords s c).card = cardAvoid σ s := by
  rcases s with _ | s
  · rw [show avoidHeadWords 0 c = Finset.univ by ext u; simp [avoidHeadWords],
      Finset.card_univ, card_wordLen, cardAvoid]; simp
  · simp only [cardAvoid, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let target := (Finset.univ.erase c) ×ˢ (Finset.univ : Finset (WordLen σ s))
    have hcard_t : target.card = (σ - 1) * σ ^ s := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
        Fintype.card_fin, Finset.card_univ, card_wordLen]
    rw [← hcard_t]
    refine Finset.card_bij
      (fun u _ ↦ (u.1[0]'(by rw [u.2]; omega), ⟨u.1.tail, by simp [u.2]⟩))
      (fun u hu ↦ Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2 (by omega), Finset.mem_univ _⟩,
          Finset.mem_univ _⟩) ?_
      fun ⟨a, rest⟩ hmem ↦ ⟨⟨a :: rest.1, by simp [rest.2]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ ↦ (Finset.mem_erase.mp (Finset.mem_product.mp hmem).1).1⟩, rfl⟩
    intro u₁ _ u₂ _ heq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg (fun p ↦ p.2.1) heq
    dsimp only at h1 h2
    have hne₁ : u₁.1 ≠ [] := List.ne_nil_of_length_pos (by rw [u₁.2]; omega)
    have hne₂ : u₂.1 ≠ [] := List.ne_nil_of_length_pos (by rw [u₂.2]; omega)
    ext1; rw [← List.cons_head_tail hne₁, ← List.cons_head_tail hne₂,
      List.head_eq_getElem_zero hne₁, List.head_eq_getElem_zero hne₂, h1, h2]

private lemma card_avoidLastWords {σ : ℕ} (l : ℕ) (c : Fin σ) :
    (avoidLastWords l c).card = cardAvoid σ l := by
  rw [← card_avoidHeadWords l c]
  refine Finset.card_bij (fun u _ ↦ ⟨u.1.reverse, by simp [u.2]⟩)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hl ↦ by
      simpa [List.getElem_reverse, u.2] using (Finset.mem_filter.mp hu).2 hl⟩)
    (fun _ _ _ _ heq ↦ WordLen.ext (List.reverse_injective (congrArg Subtype.val heq)))
    fun u hu ↦ ⟨⟨u.1.reverse, by simp [u.2]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hl ↦ by
        simpa [List.getElem_reverse, u.2] using (Finset.mem_filter.mp hu).2 hl⟩,
      WordLen.ext (List.reverse_reverse u.1)⟩

private lemma split_four_eq_iff {α : Type*} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : List α}
    (h1 : a₁.length = b₁.length) (h2 : a₂.length = b₂.length) (h3 : a₃.length = b₃.length)
    (heq : a₁ ++ a₂ ++ a₃ ++ a₄ = b₁ ++ b₂ ++ b₃ ++ b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  obtain ⟨h123, h4⟩ := List.append_inj heq (by simp [List.length_append, h1, h2, h3])
  obtain ⟨h12, h3'⟩ := List.append_inj h123 (by simp [List.length_append, h1, h2])
  obtain ⟨h1', h2'⟩ := List.append_inj h12 h1
  exact ⟨h1', h2', h3', h4⟩

private lemma getElem_mid_four {α : Type*} (a b c d : List α) (hc : 0 < c.length) :
    (a ++ b ++ c ++ d)[a.length + b.length]'(by simp; omega) = c[0]'hc := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  congr 1; simp

private lemma getElem_last_four {α : Type*} (a b c d : List α) (hd : 0 < d.length) :
    (a ++ b ++ c ++ d)[a.length + b.length + c.length]'(by simp; omega) = d[0]'hd := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

end PeriodicAndBoundaryHelpers

section CardRepSetFormula

private noncomputable def repFiberPS (σ : ℕ) {k w : ℕ} (hwk : w ≤ k) (p s : ℕ) :
    Finset {v : WordLen σ (w + k) // v ∈ repSet σ k w} :=
  (repSet σ k w).attach.filter fun v ↦
    let m := majorRunParams hwk v.1 v.2; m.2.2 = p ∧ w + k - m.2.1 = s

private lemma card_repSet_eq_sum_repFiberPS {σ k w : ℕ} (hwk : w ≤ k) :
    (repSet σ k w).card =
      ∑ p ∈ Finset.Icc 1 w, ∑ s ∈ Finset.range (w - p + 1), (repFiberPS σ hwk p s).card := by
  let S := (Finset.Icc 1 w).sigma fun p ↦ Finset.range (w - p + 1)
  let f : {v // v ∈ repSet σ k w} → Σ _p : ℕ, ℕ := fun v ↦
    let m := majorRunParams hwk v.1 v.2; ⟨m.2.2, w + k - m.2.1⟩
  have hmaps : ∀ v ∈ (repSet σ k w).attach, f v ∈ S := fun v _ ↦ by
    obtain ⟨_, hlen, hp1, hpw, hrw⟩ := majorRunParams_spec hwk v.1 v.2
    simp only [S, f, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hp1, hpw⟩, by omega⟩
  rw [← Finset.card_attach, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; ext v; simp [repFiberPS, f, Sigma.ext_iff]

private lemma mkRepWord_mem {σ k w p s : ℕ} (hwk : w ≤ k) (hp1 : 1 ≤ p) (hpw : p ≤ w)
    (hs : s ≤ w - p) (u₃ : {u // u ∈ List.primitiveWords (Fin σ) p})
    (u₁ : WordLen σ (w - p - s)) (u₄ : WordLen σ s) :
    let hu₃_len : u₃.1.length = p := (List.mem_primitiveWords_iff.mp u₃.2).1
    let v : WordLen σ (w + k) :=
      ⟨u₁.1 ++ periodicPrefix u₃.1 (by omega) k ++ u₃.1 ++ u₄.1, by
        simp only [List.length_append, u₁.2, length_periodicPrefix, hu₃_len, u₄.2]; omega⟩
    List.IsPPeriodic (v.1.slice (w - p - s) (w + k - s)) p ∧ v ∈ repSet σ k w := by
  have hu₃_len : u₃.1.length = p := (List.mem_primitiveWords_iff.mp u₃.2).1
  let v₂ := periodicPrefix u₃.1 (by omega) k
  let v : WordLen σ (w + k) := ⟨u₁.1 ++ v₂ ++ u₃.1 ++ u₄.1, by
    simp only [v₂, List.length_append, u₁.2, length_periodicPrefix, hu₃_len, u₄.2]; omega⟩
  have hslice : v.1.slice (w - p - s) (w + k - s) = v₂ ++ u₃.1 := by
    change (u₁.1 ++ v₂ ++ u₃.1 ++ u₄.1).slice (w - p - s) (w + k - s) = v₂ ++ u₃.1
    rw [show u₁.1 ++ v₂ ++ u₃.1 ++ u₄.1 = u₁.1 ++ ((v₂ ++ u₃.1) ++ u₄.1) by
        simp [List.append_assoc],
      List.slice_def, List.drop_left' u₁.2, show w + k - s - (w - p - s) = k + p by omega,
      List.take_left' (by rw [List.length_append, length_periodicPrefix, hu₃_len])]
  have hper : List.IsPPeriodic (v.1.slice (w - p - s) (w + k - s)) p :=
    hslice ▸ isPPeriodic_periodicPrefix_append (List.mem_primitiveWords_iff.mp u₃.2).2 hu₃_len
      (by omega)
  exact ⟨hper, (exists_isMajorRun_extending_isPPeriodic hwk (by omega) hp1 (by omega) hper).1⟩

private lemma card_repFiberPS {σ k w : ℕ} (hwk : w ≤ k) {p s : ℕ}
    (hp1 : 1 ≤ p) (hpw : p ≤ w) (hs : s ≤ w - p) :
    (repFiberPS σ hwk p s).card =
      (List.primitiveWords (Fin σ) p).card * (σ ^ (w - p - s) * cardAvoid σ s) := by
  let P := (List.primitiveWords (Fin σ) p).attach
  let fiberU (u₃ : {u // u ∈ List.primitiveWords (Fin σ) p}) :=
    (Finset.univ : Finset (WordLen σ (w - p - s))) ×ˢ
      avoidHeadWords s (u₃.1[0]'(by rw [(List.mem_primitiveWords_iff.mp u₃.2).1]; omega))
  let dom := P.sigma fiberU
  have hcard_dom : dom.card =
      (List.primitiveWords (Fin σ) p).card * (σ ^ (w - p - s) * cardAvoid σ s) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun u₃ _ ↦ by
      rw [Finset.card_product, Finset.card_univ, card_wordLen, card_avoidHeadWords],
      Finset.sum_const, Finset.card_attach, smul_eq_mul]
  rw [← hcard_dom]; symm
  let build (item : Σ u₃ : {u // u ∈ List.primitiveWords (Fin σ) p},
      WordLen σ (w - p - s) × WordLen σ s) : {v : WordLen σ (w + k) // v ∈ repSet σ k w} :=
    have hu₃_len : item.1.1.length = p := (List.mem_primitiveWords_iff.mp item.1.2).1
    ⟨⟨item.2.1.1 ++ periodicPrefix item.1.1 (by omega) k ++ item.1.1 ++ item.2.2.1, by
        simp only [List.length_append, item.2.1.2, length_periodicPrefix, hu₃_len, item.2.2.2]
        omega⟩, (mkRepWord_mem hwk hp1 hpw hs item.1 item.2.1 item.2.2).2⟩
  refine Finset.card_bij (fun item _ ↦ build item) ?_ ?_ ?_
  · rintro ⟨u₃, u₁, u₄⟩ hitem
    have hu₄_mem := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hitem).2).2).2
    have hu₃_len : u₃.1.length = p := (List.mem_primitiveWords_iff.mp u₃.2).1
    have hper := (mkRepWord_mem hwk hp1 hpw hs u₃ u₁ u₄).1
    let v := (build ⟨u₃, u₁, u₄⟩).1
    obtain ⟨hv_rep, l', r', hl', hr', hmaj, _⟩ :=
      exists_isMajorRun_extending_isPPeriodic hwk (v := v) (by omega) hp1 (by omega) hper
    have hr'_eq : r' = w + k - s := by
      have hr'_le : r' ≤ w + k := v.2 ▸ hmaj.isRun.le_length
      by_contra hne
      have hs_pos : 0 < s := by omega
      have hlen_s := List.length_slice_of_le (l := l') hmaj.isRun.le_length
      have hstep := hmaj.isRun.hasBoundedPeriod.getElem_eq_add
        (i := w + k - s - p - l') (by rw [hlen_s]; omega)
      rw [List.getElem_slice, List.getElem_slice] at hstep
      let v₂ := periodicPrefix u₃.1 (by omega) k
      have hg1 : v.1[w + k - s - p]'(by rw [v.2]; omega) = u₃.1[0]'(by omega) := by
        have hidx : u₁.1.length + v₂.length = w + k - s - p := by
          rw [u₁.2, length_periodicPrefix]; omega
        simpa only [hidx] using getElem_mid_four u₁.1 v₂ u₃.1 u₄.1 (by omega)
      have hg2 : v.1[w + k - s]'(by rw [v.2]; omega) = u₄.1[0]'(by rw [u₄.2]; exact hs_pos) := by
        have hidx : u₁.1.length + v₂.length + u₃.1.length = w + k - s := by
          rw [u₁.2, length_periodicPrefix, hu₃_len]; omega
        simpa only [hidx] using getElem_last_four u₁.1 v₂ u₃.1 u₄.1 (by rw [u₄.2]; exact hs_pos)
      have heq_c : u₃.1[0]'(by omega) = u₄.1[0]'(by rw [u₄.2]; exact hs_pos) := by
        rw [← hg1, ← hg2]
        simpa only [show l' + (w + k - s - p - l') = w + k - s - p by omega,
          show l' + (w + k - s - p - l' + p) = w + k - s by omega] using hstep
      exact hu₄_mem hs_pos heq_c.symm
    subst hr'_eq
    have hpar := majorRunParams_eq_of_isMajorRun hwk (build ⟨u₃, u₁, u₄⟩).2 hmaj
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    change (majorRunParams hwk v (build ⟨u₃, u₁, u₄⟩).2).2.2 = p ∧
      w + k - (majorRunParams hwk v (build ⟨u₃, u₁, u₄⟩).2).2.1 = s
    rw [hpar]; dsimp only; exact ⟨rfl, by omega⟩
  · rintro ⟨x₃, x₁, x₄⟩ _ ⟨y₃, y₁, y₄⟩ _ heq
    obtain ⟨h1, _, h3, h4⟩ := split_four_eq_iff (by rw [x₁.2, y₁.2])
      (by rw [length_periodicPrefix, length_periodicPrefix])
      (by rw [(List.mem_primitiveWords_iff.mp x₃.2).1, (List.mem_primitiveWords_iff.mp y₃.2).1])
      (congrArg (fun z : {v // v ∈ repSet σ k w} ↦ z.1.1) heq)
    have hx₃ : x₃ = y₃ := Subtype.ext h3; subst hx₃
    have hx₁ : x₁ = y₁ := WordLen.ext h1; have hx₄ : x₄ = y₄ := WordLen.ext h4
    subst hx₁; subst hx₄; rfl
  · intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hp_eq, hs_eq⟩
    obtain ⟨hmaj, hlen, _, _, hrw⟩ := majorRunParams_spec hwk v.1 v.2
    set m := majorRunParams hwk v.1 v.2
    have hr_eq : m.2.1 = w + k - s := by omega
    rw [hp_eq, hr_eq] at hmaj hlen
    set r := w + k - s
    let u₁ : WordLen σ (w - p - s) := ⟨v.1.1.slice 0 (r - p - k), by
      rw [List.length_slice_of_le (by rw [v.1.2]; omega)]; omega⟩
    let raw₃ := v.1.1.slice (r - p) r
    have hraw₃_len : raw₃.length = p := by
      rw [List.length_slice_of_le (l := r - p) hmaj.isRun.le_length]; omega
    let u₃ : {u // u ∈ List.primitiveWords (Fin σ) p} :=
      ⟨raw₃, List.mem_primitiveWords_iff.mpr ⟨hraw₃_len, hmaj.isRun.isPrimitive_slice_suffix⟩⟩
    let u₄ : WordLen σ s :=
      ⟨v.1.1.slice r (w + k), by rw [List.length_slice_of_le (by rw [v.1.2])]; omega⟩
    have hu₄_avoid : u₄ ∈ avoidHeadWords s (u₃.1[0]'(by rw [hraw₃_len]; omega)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs_pos ↦ by
        simpa only [v.1.2, u₃, raw₃, u₄] using
          (majorRun_right_mismatch hmaj.isRun (by rw [v.1.2]; omega)).symm⟩
    have hv₂_eq : periodicPrefix u₃.1 (by rw [hraw₃_len]; omega) k =
        v.1.1.slice (r - p - k) (r - p) :=
      majorRun_k_core_unique hmaj.isRun hlen (length_periodicPrefix _ _ k)
        (hasBoundedPeriod_periodicPrefix_append' _ hraw₃_len k)
    refine ⟨⟨u₃, u₁, u₄⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hu₄_avoid⟩⟩, ?_⟩
    ext1; ext1; change u₁.1 ++ periodicPrefix u₃.1 _ k ++ raw₃ ++ u₄.1 = v.1.1
    rw [hv₂_eq]; dsimp only [u₁, raw₃, u₄]
    rw [← List.slice_eq_append v.1.1 (Nat.zero_le _) (by omega),
      ← List.slice_eq_append v.1.1 (Nat.zero_le _) (by omega),
      ← List.slice_eq_append v.1.1 (Nat.zero_le _) (by omega)]
    have hfull := List.slice_full v.1.1; rwa [v.1.2] at hfull

/-- Exact cardinality formula for $\mathrm{Rep}_{\sigma,k,w}$ when $1 \le \sigma$ and $w \le k$:
$$|\mathrm{Rep}_{\sigma,k,w}| = \sum_{p=1}^w \mathrm{prim}_\sigma(p)\, \sigma^{w - p}
  \left(w - p + 1 - \frac{w - p}{\sigma}\right).$$ -/
theorem card_repSet_eq {σ k w : ℕ} (hσ : 1 ≤ σ) (hwk : w ≤ k) :
    ((repSet σ k w).card : ℚ) =
      ∑ p ∈ Finset.Icc 1 w, (List.primCount σ p : ℚ) * (σ : ℚ) ^ (w - p) *
        ((w : ℚ) - (p : ℚ) + 1 - ((w : ℚ) - (p : ℚ)) / (σ : ℚ)) := by
  rw [card_repSet_eq_sum_repFiberPS hwk, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hpw⟩
  have hprim_cast : ((List.primitiveWords (Fin σ) p).card : ℚ) = (List.primCount σ p : ℚ) := by
    have hz := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := p) hp1
    rw [Fintype.card_fin] at hz; exact_mod_cast hz
  have hsum_s : (∑ s ∈ Finset.range (w - p + 1), (repFiberPS σ hwk p s).card : ℕ) =
      (List.primitiveWords (Fin σ) p).card *
        (σ ^ (w - p) + (w - p) * ((σ - 1) * σ ^ (w - p - 1))) := by
    rw [Finset.sum_congr rfl fun s hs ↦
      card_repFiberPS hwk hp1 hpw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), ← Finset.mul_sum]
    congr 1
    rcases Nat.eq_zero_or_pos (w - p) with hd0 | hd_pos
    · rw [hd0]; simp [cardAvoid]
    · rw [show Finset.range (w - p + 1) = insert 0 (Finset.Icc 1 (w - p)) by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
      simp only [Nat.sub_zero, cardAvoid, ↓reduceIte, mul_one]; congr 1
      have hpos_term : ∀ s ∈ Finset.Icc 1 (w - p),
          σ ^ (w - p - s) * (if s = 0 then 1 else (σ - 1) * σ ^ (s - 1)) =
            (σ - 1) * σ ^ (w - p - 1) := fun s hs ↦ by
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hsd⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        calc σ ^ (w - p - s) * ((σ - 1) * σ ^ (s - 1))
            = (σ - 1) * (σ ^ (w - p - s) * σ ^ (s - 1)) := by ring
          _ = (σ - 1) * σ ^ (w - p - 1) := by rw [← pow_add]; congr 2; omega
      rw [Finset.sum_congr rfl hpos_term, Finset.sum_const, Nat.card_Icc,
        show w - p + 1 - 1 = w - p by omega, smul_eq_mul]
  rw [hsum_s, Nat.cast_mul, hprim_cast, mul_assoc]; congr 1
  have hσ_ne : (σ : ℚ) ≠ 0 := by positivity
  rcases eq_or_lt_of_le hpw with rfl | hplt
  · simp
  · have hpow : (σ : ℚ) ^ (w - p) = (σ : ℚ) ^ (w - p - 1) * (σ : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    push_cast [Nat.cast_sub hpw, Nat.cast_sub hσ]; rw [hpow]; field_simp; ring

end CardRepSetFormula

section SumProbGamechangerFormula

private noncomputable def repFiberTPL (σ : ℕ) {k w : ℕ} (hwk : w ≤ k) (t p l : ℕ) :
    Finset {v : WordLen σ (w + k) // v ∈ repSet σ k w} :=
  (repSet σ k w).attach.filter fun v ↦
    let mr := majorRunParams hwk v.1 v.2; distinctKMers k v.1 = t ∧ mr.2.2 = p ∧ mr.1 = l

private lemma sum_repSet_eq_sum_repFiberTPL {σ k w : ℕ} (hwk : w ≤ k) :
    ∑ v ∈ repSet σ k w, probGamechanger σ k w v =
      ∑ t ∈ Finset.Icc 1 w, ∑ p ∈ Finset.Icc 1 t, ∑ l ∈ Finset.range (t - p + 1),
        ∑ v ∈ repFiberTPL σ hwk t p l, probGamechanger σ k w v.1 := by
  let S := (Finset.Icc 1 w).sigma fun t ↦
    (Finset.Icc 1 t).sigma fun p ↦ Finset.range (t - p + 1)
  let f : {v // v ∈ repSet σ k w} → Σ _t : ℕ, Σ _p : ℕ, ℕ := fun v ↦
    let mr := majorRunParams hwk v.1 v.2; ⟨distinctKMers k v.1, ⟨mr.2.2, mr.1⟩⟩
  have hmaps : ∀ v ∈ (repSet σ k w).attach, f v ∈ S := fun v _ ↦ by
    obtain ⟨hmaj, hlen, hp1, _, hrw⟩ := majorRunParams_spec hwk v.1 v.2
    have ht1 := one_le_distinctKMers k v.1 (by omega)
    have htw := (mem_repSet_iff_distinctKMers_lt v.1).mp v.2
    have hpt := (period_le_distinctKMers_le_of_isMajorRun hwk hmaj hlen).1
    have hadd := distinctKMers_add_length_of_isMajorRun hwk hmaj hlen
    simp only [S, f, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨ht1, by omega⟩, ⟨hp1, hpt⟩, by omega⟩
  rw [← Finset.sum_attach (repSet σ k w) (probGamechanger σ k w),
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  simp only [S, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; ext v; simp [repFiberTPL, f, Sigma.ext_iff]

private lemma card_repFiberTPL {σ k w : ℕ} (hwk : w ≤ k) {t p l : ℕ}
    (htw : t ≤ w) (hp1 : 1 ≤ p) (hpt : p ≤ t) (hl : l ≤ t - p) :
    (repFiberTPL σ hwk t p l).card =
      (List.primitiveWords (Fin σ) p).card * (cardAvoid σ l * cardAvoid σ (t - p - l)) := by
  let m := w + k - t; let s := t - p - l
  let P := (List.primitiveWords (Fin σ) p).attach
  let runOf (u₃ : {u // u ∈ List.primitiveWords (Fin σ) p}) : List (Fin σ) :=
    periodicPrefix u₃.1 (by rw [(List.mem_primitiveWords_iff.mp u₃.2).1]; omega) m ++ u₃.1
  have hrunOf_len : ∀ u₃, (runOf u₃).length = m + p := fun u₃ ↦ by
    rw [List.length_append, length_periodicPrefix, (List.mem_primitiveWords_iff.mp u₃.2).1]
  let fiberU (u₃ : {u // u ∈ List.primitiveWords (Fin σ) p}) :=
    avoidLastWords l ((runOf u₃)[p - 1]'(by rw [hrunOf_len u₃]; omega)) ×ˢ
      avoidHeadWords s (u₃.1[0]'(by rw [(List.mem_primitiveWords_iff.mp u₃.2).1]; omega))
  let dom := P.sigma fiberU
  have hcard_dom : dom.card =
      (List.primitiveWords (Fin σ) p).card * (cardAvoid σ l * cardAvoid σ s) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun u₃ _ ↦ by
      rw [Finset.card_product, card_avoidLastWords, card_avoidHeadWords],
      Finset.sum_const, Finset.card_attach, smul_eq_mul]
  rw [← hcard_dom]; symm
  let build (item : Σ u₃ : {u // u ∈ List.primitiveWords (Fin σ) p},
      WordLen σ l × WordLen σ s) : {v : WordLen σ (w + k) // v ∈ repSet σ k w} :=
    let x := runOf item.1
    have hx_len : x.length = m + p := hrunOf_len item.1
    let v : WordLen σ (w + k) := ⟨item.2.1.1 ++ x ++ item.2.2.1, by
      rw [List.length_append, List.length_append, item.2.1.2, hx_len, item.2.2.2]; omega⟩
    have hx_per : List.IsPPeriodic x p :=
      isPPeriodic_periodicPrefix_append (List.mem_primitiveWords_iff.mp item.1.2).2
        (List.mem_primitiveWords_iff.mp item.1.2).1 (by omega)
    have hslice_x : v.1.slice l (l + (m + p)) = x := by
      change (item.2.1.1 ++ x ++ item.2.2.1).slice l (l + (m + p)) = x
      rw [List.slice_def, List.append_assoc, List.drop_left' item.2.1.2,
        Nat.add_sub_cancel_left, List.take_left' hx_len]
    ⟨v, mem_repSet_of_hasBoundedPeriod_slice (by omega) hp1 (by omega)
      (hslice_x ▸ hx_per.hasBoundedPeriod (List.ne_nil_of_length_pos (by omega)))⟩
  refine Finset.card_bij (fun item _ ↦ build item) ?_ ?_ ?_
  · rintro ⟨u₃, u₁, u₄⟩ hitem
    rcases Finset.mem_sigma.mp hitem with ⟨_, hpair⟩
    have hu₁_mem := (Finset.mem_filter.mp (Finset.mem_product.mp hpair).1).2
    have hu₄_mem := (Finset.mem_filter.mp (Finset.mem_product.mp hpair).2).2
    let x := runOf u₃
    have hx_len : x.length = m + p := hrunOf_len u₃
    have hx_per : List.IsPPeriodic x p :=
      isPPeriodic_periodicPrefix_append (List.mem_primitiveWords_iff.mp u₃.2).2
        (List.mem_primitiveWords_iff.mp u₃.2).1 (by omega)
    have hx_suf0 : x[x.length - p]'(by have := hx_per.le_half_length; omega) =
        u₃.1[0]'(by rw [(List.mem_primitiveWords_iff.mp u₃.2).1]; omega) := by
      have hplen : (periodicPrefix u₃.1
          (by rw [(List.mem_primitiveWords_iff.mp u₃.2).1]; omega) m).length = m :=
        length_periodicPrefix _ _ m
      simp only [show x.length - p = m by omega]; dsimp only [x, runOf]
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    have hmaj0 : List.IsMajorRun (u₁.1 ++ x ++ u₄.1) u₁.1.length (u₁.1.length + x.length) p := by
      rw [isMajorRun_append_iff hp1 hx_per]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, by rw [u₁.2, u₄.2, hx_len]; omega⟩
      · simpa only [u₁.2] using hu₁_mem (by rw [← u₁.2]; exact h1)
      · rw [hx_suf0]; simpa only [u₄.2] using (hu₄_mem (by rw [← u₄.2]; exact h2)).symm
    have hmaj : List.IsMajorRun (build ⟨u₃, u₁, u₄⟩).1.1 l (l + (m + p)) p := by
      simpa only [u₁.2, hx_len] using hmaj0
    have hpar := majorRunParams_eq_of_isMajorRun hwk (build ⟨u₃, u₁, u₄⟩).2 hmaj
    have hdist : distinctKMers k (build ⟨u₃, u₁, u₄⟩).1 = t := by
      rw [distinctKMers_eq_of_isMajorRun hwk hmaj (by omega)]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    change distinctKMers k (build ⟨u₃, u₁, u₄⟩).1 = t ∧
      (majorRunParams hwk (build ⟨u₃, u₁, u₄⟩).1 (build ⟨u₃, u₁, u₄⟩).2).2.2 = p ∧
      (majorRunParams hwk (build ⟨u₃, u₁, u₄⟩).1 (build ⟨u₃, u₁, u₄⟩).2).1 = l
    rw [hdist, hpar]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨x₃, x₁, x₄⟩ _ ⟨y₃, y₁, y₄⟩ _ heq
    have hval : x₁.1 ++ periodicPrefix x₃.1
          (by rw [(List.mem_primitiveWords_iff.mp x₃.2).1]; omega) m ++ x₃.1 ++ x₄.1 =
        y₁.1 ++ periodicPrefix y₃.1
          (by rw [(List.mem_primitiveWords_iff.mp y₃.2).1]; omega) m ++ y₃.1 ++ y₄.1 := by
      simpa only [build, runOf, List.append_assoc] using
        congrArg (fun z : {v // v ∈ repSet σ k w} ↦ z.1.1) heq
    obtain ⟨h1, _, h3, h4⟩ := split_four_eq_iff (by rw [x₁.2, y₁.2])
      (by rw [length_periodicPrefix, length_periodicPrefix])
      (by rw [(List.mem_primitiveWords_iff.mp x₃.2).1, (List.mem_primitiveWords_iff.mp y₃.2).1])
      hval
    have hx₃ : x₃ = y₃ := Subtype.ext h3; subst hx₃
    have hx₁ : x₁ = y₁ := WordLen.ext h1; have hx₄ : x₄ = y₄ := WordLen.ext h4
    subst hx₁; subst hx₄; rfl
  · intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨ht_eq, hp_eq, hl_eq⟩
    obtain ⟨hmaj, hlen, _, _, hrw⟩ := majorRunParams_spec hwk v.1 v.2
    obtain ⟨hcat, hl1, hl2, hl3, hl4, _, hprim, _, hmisL, hmisR⟩ :=
      majorRunParams_decomp hwk v.1 v.2
    set mr := majorRunParams hwk v.1 v.2
    have hadd := distinctKMers_add_length_of_isMajorRun hwk hmaj hlen
    let u₁ : WordLen σ l := ⟨v.1.1.slice 0 mr.1, by rw [hl1, hl_eq]⟩
    let raw₃ := v.1.1.slice (mr.2.1 - mr.2.2) mr.2.1
    have hraw₃_len : raw₃.length = p := by rw [hl3, hp_eq]
    let u₃ : {u // u ∈ List.primitiveWords (Fin σ) p} :=
      ⟨raw₃, List.mem_primitiveWords_iff.mpr ⟨hraw₃_len, hprim⟩⟩
    let u₄ : WordLen σ s := ⟨v.1.1.slice mr.2.1 (w + k), by rw [hl4]; omega⟩
    have hv₂_eq : periodicPrefix u₃.1 (by rw [hraw₃_len]; omega) m =
        v.1.1.slice mr.1 (mr.2.1 - mr.2.2) :=
      majorRun_v2_unique hmaj.isRun (by rw [length_periodicPrefix]; omega)
        (hasBoundedPeriod_periodicPrefix_append' _ hl3 m)
    have hrun_eq : runOf u₃ = v.1.1.slice mr.1 (mr.2.1 - mr.2.2) ++ raw₃ := by
      simp only [runOf, hv₂_eq, u₃]
    have hu₁_avoid : u₁ ∈ avoidLastWords l ((runOf u₃)[p - 1]'(by rw [hrunOf_len u₃]; omega)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hl_pos ↦ by
        have hmL := hmisL (by omega) (by rw [hl1]; omega)
          (by rw [List.length_append, hl2, hl3]; omega)
        intro heq_c; apply hmL
        calc (v.1.1.slice 0 mr.1)[mr.1 - 1]'(by rw [hl1]; omega)
            = u₁.1[l - 1]'(by rw [u₁.2]; omega) := by dsimp only [u₁]; congr 1; omega
          _ = (runOf u₃)[p - 1]'(by rw [hrunOf_len u₃]; omega) := heq_c
          _ = (v.1.1.slice mr.1 (mr.2.1 - mr.2.2) ++ raw₃)[mr.2.2 - 1]'(by
                rw [List.length_append, hl2, hraw₃_len]; omega) := by
                simp only [hrun_eq, hp_eq]⟩
    have hu₄_avoid : u₄ ∈ avoidHeadWords s (u₃.1[0]'(by rw [hraw₃_len]; omega)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs_pos ↦
        (hmisR (by omega) (by rw [hl3]; omega) (by rw [hl4]; omega)).symm⟩
    refine ⟨⟨u₃, u₁, u₄⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
      Finset.mem_product.mpr ⟨hu₁_avoid, hu₄_avoid⟩⟩, ?_⟩
    ext1; ext1; change u₁.1 ++ runOf u₃ ++ u₄.1 = v.1.1; rw [hrun_eq]
    simpa only [u₁, u₄, raw₃, List.append_assoc] using hcat

/-- Weighted sum of gamechanger probabilities over $\mathrm{Rep}_{\sigma,k,w}$ when $1 \le \sigma$
and $w \le k$:
$$\sum_{v \in \mathrm{Rep}_{\sigma,k,w}} P_{\sigma,k}(v) =
  \sum_{t=1}^w \frac{1}{t} \left(\mathrm{prim}_\sigma(t) +
    \sum_{p=1}^{t-1} \mathrm{prim}_\sigma(p)\, \sigma^{t - p}
      \left(2t - 2p + 1 - \frac{4t - 4p - 1}{\sigma} + \frac{2t - 2p - 2}{\sigma^2}\right)\right).$$
-/
theorem sum_probGamechanger_repSet_eq {σ k w : ℕ} (hσ : 1 ≤ σ) (hwk : w ≤ k) :
    ∑ v ∈ repSet σ k w, probGamechanger σ k w v =
      ∑ t ∈ Finset.Icc 1 w, (1 / (t : ℚ)) * ((List.primCount σ t : ℚ) +
        ∑ p ∈ Finset.Icc 1 (t - 1), (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t - p) *
          (2 * (t : ℚ) - 2 * (p : ℚ) + 1 - (4 * (t : ℚ) - 4 * (p : ℚ) - 1) / (σ : ℚ) +
            (2 * (t : ℚ) - 2 * (p : ℚ) - 2) / (σ : ℚ) ^ 2)) := by
  rw [sum_repSet_eq_sum_repFiberTPL hwk]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rcases Finset.mem_Icc.mp ht with ⟨ht1, htw⟩
  have hfiber_sum : ∀ p ∈ Finset.Icc 1 t, ∀ l ∈ Finset.range (t - p + 1),
      ∑ v ∈ repFiberTPL σ hwk t p l, probGamechanger σ k w v.1 =
        (1 / (t : ℚ)) * (((repFiberTPL σ hwk t p l).card : ℚ) *
          (if 0 < t - p - l then (2 : ℚ) else 1)) := fun p _ l hl ↦ by
    have hl_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hconst : ∀ v ∈ repFiberTPL σ hwk t p l,
        probGamechanger σ k w v.1 =
          (if 0 < t - p - l then (2 : ℚ) else 1) / (t : ℚ) := fun v hv ↦ by
      rcases (Finset.mem_filter.mp hv).2 with ⟨ht_eq, hp_eq, hl_eq⟩
      obtain ⟨hmaj, hlen, _, _, hrw⟩ := majorRunParams_spec hwk v.1 v.2
      have hadd := distinctKMers_add_length_of_isMajorRun hwk hmaj hlen
      rw [probGamechanger_eq_of_mem_repSet hwk v.2, ht_eq]
      have hiff : (majorRunParams hwk v.1 v.2).2.1 < w + k ↔ 0 < t - p - l := by omega
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_p :
      ∑ p ∈ Finset.Icc 1 t, ∑ l ∈ Finset.range (t - p + 1),
        ∑ v ∈ repFiberTPL σ hwk t p l, probGamechanger σ k w v.1 =
      (1 / (t : ℚ)) * ∑ p ∈ Finset.Icc 1 t, ∑ l ∈ Finset.range (t - p + 1),
        ((repFiberTPL σ hwk t p l).card : ℚ) * (if 0 < t - p - l then (2 : ℚ) else 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl ↦ hfiber_sum p hp l hl
  rw [hsum_p]; congr 1
  rw [show Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) by
    ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega)]
  have hpt_term :
      ∑ l ∈ Finset.range (t - t + 1),
        ((repFiberTPL σ hwk t t l).card : ℚ) * (if 0 < t - t - l then (2 : ℚ) else 1) =
      (List.primCount σ t : ℚ) := by
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, lt_self_iff_false,
      ↓reduceIte, mul_one]
    rw [card_repFiberTPL hwk htw ht1 le_rfl (by omega)]
    simp only [Nat.sub_self, cardAvoid, ↓reduceIte, mul_one]
    have hz := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := t) ht1
    rw [Fintype.card_fin] at hz; exact_mod_cast hz
  rw [hpt_term]; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hpt1⟩
  have hpt : p ≤ t := by omega
  have hd_pos : 1 ≤ t - p := by omega
  set d := t - p
  have hprim_cast : ((List.primitiveWords (Fin σ) p).card : ℚ) = (List.primCount σ p : ℚ) := by
    have hz := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := p) hp1
    rw [Fintype.card_fin] at hz; exact_mod_cast hz
  have hcard_l :
      ∑ l ∈ Finset.range (d + 1),
        ((repFiberTPL σ hwk t p l).card : ℚ) * (if 0 < d - l then (2 : ℚ) else 1) =
      (List.primCount σ p : ℚ) * ∑ l ∈ Finset.range (d + 1),
        ((cardAvoid σ l : ℚ) * (cardAvoid σ (d - l) : ℚ) *
          (if 0 < d - l then (2 : ℚ) else 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [card_repFiberTPL hwk htw hp1 hpt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
      Nat.cast_mul, Nat.cast_mul, hprim_cast]; ring
  rw [hcard_l, mul_assoc]; congr 1
  have hσ_ne : (σ : ℚ) ≠ 0 := by positivity
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · rw [← hd1, show Finset.range (1 + 1) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp only [cardAvoid, Nat.sub_zero, Nat.sub_self, one_ne_zero, ↓reduceIte, zero_lt_one,
      lt_self_iff_false, pow_zero, mul_one, Nat.cast_one, one_mul]
    have hd_cast : (t : ℚ) - (p : ℚ) = 1 := by
      have : t = p + 1 := by omega
      subst this; push_cast; ring
    push_cast [Nat.cast_sub hσ]
    rw [show (2 : ℚ) * (t : ℚ) - 2 * (p : ℚ) + 1 = 3 by linarith,
      show (4 : ℚ) * (t : ℚ) - 4 * (p : ℚ) - 1 = 3 by linarith,
      show (2 : ℚ) * (t : ℚ) - 2 * (p : ℚ) - 2 = 0 by linarith]; field_simp; ring
  · rw [show Finset.range (d + 1) = insert d (insert 0 (Finset.Icc 1 (d - 1))) by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp)]
    have hmid_l : ∀ l ∈ Finset.Icc 1 (d - 1),
        (cardAvoid σ l : ℚ) * (cardAvoid σ (d - l) : ℚ) *
          (if 0 < d - l then (2 : ℚ) else 1) =
        2 * (((σ : ℚ) - 1) ^ 2 * (σ : ℚ) ^ (d - 2)) := fun l hl ↦ by
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hld⟩
      simp only [cardAvoid, show l ≠ 0 by omega, show d - l ≠ 0 by omega,
        show 0 < d - l by omega, ↓reduceIte]
      push_cast [Nat.cast_sub hσ]
      have hpow : (σ : ℚ) ^ (l - 1) * (σ : ℚ) ^ (d - l - 1) = (σ : ℚ) ^ (d - 2) := by
        rw [← pow_add]; congr 1; omega
      calc ((σ : ℚ) - 1) * (σ : ℚ) ^ (l - 1) * (((σ : ℚ) - 1) * (σ : ℚ) ^ (d - l - 1)) * 2
          = 2 * (((σ : ℚ) - 1) ^ 2 * ((σ : ℚ) ^ (l - 1) * (σ : ℚ) ^ (d - l - 1))) := by ring
        _ = 2 * (((σ : ℚ) - 1) ^ 2 * (σ : ℚ) ^ (d - 2)) := by rw [hpow]
    rw [Finset.sum_congr rfl hmid_l, Finset.sum_const, Nat.card_Icc,
      show d - 1 + 1 - 1 = d - 1 by omega, nsmul_eq_mul]
    simp only [Nat.sub_self, Nat.sub_zero, lt_self_iff_false, show 0 < d by omega,
      cardAvoid, show d ≠ 0 by omega, ↓reduceIte, mul_one, one_mul, Nat.cast_one]
    have hpow1 : (σ : ℚ) ^ (d - 1) = (σ : ℚ) ^ (d - 2) * (σ : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    have hpow2 : (σ : ℚ) ^ d = (σ : ℚ) ^ (d - 2) * (σ : ℚ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hd_sub : ((d - 1 : ℕ) : ℚ) = (t : ℚ) - (p : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), show (d : ℚ) = ((t - p : ℕ) : ℚ) from rfl,
        Nat.cast_sub hpt, Nat.cast_one]
    push_cast [Nat.cast_sub hσ]; rw [hd_sub, hpow1, hpow2]; field_simp; ring

end SumProbGamechangerFormula

section DeviationFormula

/-- Explicit $k$-independent closed formula for $\mathrm{dev}_\sigma(k, w)$ when $w \le k$. -/
def devFormula (σ w : ℕ) : ℚ :=
  (∑ t ∈ Finset.Icc 1 w, (1 / (t : ℚ)) * ((List.primCount σ t : ℚ) +
    ∑ p ∈ Finset.Icc 1 (t - 1), (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t - p) *
      (2 * (t : ℚ) - 2 * (p : ℚ) + 1 - (4 * (t : ℚ) - 4 * (p : ℚ) - 1) / (σ : ℚ) +
        (2 * (t : ℚ) - 2 * (p : ℚ) - 2) / (σ : ℚ) ^ 2))) -
  (2 / ((w : ℚ) + 1)) * ∑ p ∈ Finset.Icc 1 w, (List.primCount σ p : ℚ) * (σ : ℚ) ^ (w - p) *
    ((w : ℚ) - (p : ℚ) + 1 - ((w : ℚ) - (p : ℚ)) / (σ : ℚ))

/-- Definitional unfolding of `devFormula`. -/
theorem devFormula_def (σ w : ℕ) :
    devFormula σ w =
      (∑ t ∈ Finset.Icc 1 w, (1 / (t : ℚ)) * ((List.primCount σ t : ℚ) +
        ∑ p ∈ Finset.Icc 1 (t - 1), (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t - p) *
          (2 * (t : ℚ) - 2 * (p : ℚ) + 1 - (4 * (t : ℚ) - 4 * (p : ℚ) - 1) / (σ : ℚ) +
            (2 * (t : ℚ) - 2 * (p : ℚ) - 2) / (σ : ℚ) ^ 2))) -
      (2 / ((w : ℚ) + 1)) * ∑ p ∈ Finset.Icc 1 w, (List.primCount σ p : ℚ) * (σ : ℚ) ^ (w - p) *
        ((w : ℚ) - (p : ℚ) + 1 - ((w : ℚ) - (p : ℚ)) / (σ : ℚ)) := rfl

/-- At $w = 0$, `devFormula σ 0 = 0`. -/
@[simp, grind =]
theorem devFormula_zero (σ : ℕ) : devFormula σ 0 = 0 := by simp [devFormula_def]

/-- At $w = 1$, `devFormula σ 1 = 0`. -/
@[simp]
theorem devFormula_one (σ : ℕ) : devFormula σ 1 = 0 := by
  simp only [devFormula_def, Finset.Icc_self, Nat.sub_self,
    Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.sum_empty, add_zero, Finset.sum_singleton,
    List.primCount_one, Int.cast_natCast, Nat.cast_one, div_one, one_mul, pow_zero, mul_one,
    sub_self, zero_div, sub_zero]
  norm_num

/-- Whenever $1 \le \sigma$ and $w \le k$, `deviation σ k w = devFormula σ w`. -/
theorem deviation_eq_devFormula {σ k w : ℕ} (hσ : 1 ≤ σ) (hwk : w ≤ k) :
    deviation σ k w = devFormula σ w := by
  rw [deviation_def, sum_probGamechanger_repSet_eq hσ hwk, card_repSet_eq hσ hwk, devFormula_def]

/-- Independence of $\mathrm{dev}_\sigma(k, w)$ from $k$ throughout $w \le k_1, w \le k_2$
(for $1 \le \sigma$). -/
theorem deviation_indep_k {σ k₁ k₂ w : ℕ} (hσ : 1 ≤ σ) (hw₁ : w ≤ k₁) (hw₂ : w ≤ k₂) :
    deviation σ k₁ w = deviation σ k₂ w := by
  rw [deviation_eq_devFormula hσ hw₁, deviation_eq_devFormula hσ hw₂]

/-- Closed-form expected density formula for random minimizers when
$1 \le \sigma, 1 \le w \le k$. -/
theorem randDensity_eq_smallW_formula {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) (hwk : w ≤ k) :
    randDensity σ k w = 2 / ((w : ℚ) + 1) + devFormula σ w / (σ : ℚ) ^ (w + k) := by
  rw [randDensity_eq_two_div_add_deviation hσ hw, deviation_eq_devFormula hσ hwk]

end DeviationFormula

end Papers.arxiv_2410_16968

end

public section

namespace Papers.arxiv_2410_16968

section FastSmallWAlgorithm

private def initPowLoop (σ : ℤ) : ℕ → ℤ → Array ℤ → ℕ → Array ℤ × ℕ
  | 0, _, arr, ops => (arr, ops)
  | rem + 1, cur, arr, ops =>
    let next := cur * σ; initPowLoop σ rem next (arr.push next) (ops + 1)

private def sieveInner (i : ℕ) (val : ℤ) : ℕ → ℕ → Array ℤ → ℕ → Array ℤ × ℕ
  | 0, _, arr, ops => (arr, ops)
  | cnt + 1, j, arr, ops => sieveInner i val cnt (j + i) (arr.modify j (· - val)) (ops + 1)

private def sieveOuter (w : ℕ) : ℕ → ℕ → Array ℤ → ℕ → Array ℤ × ℕ
  | 0, _, arr, ops => (arr, ops)
  | rem + 1, i, arr, ops =>
    let val := arr[i]?.getD 0
    let (arr', ops') := sieveInner i val (w / i - 1) (2 * i) arr (ops + 1)
    sieveOuter w rem (i + 1) arr' ops'

/-- Divisor-subtraction sieve returning `#[0, prim_σ(1), ..., prim_σ(w)]` and exact step count. -/
def computePrimSieveRun (σ w : ℕ) : Array ℤ × ℕ :=
  let (arr₀, ops₀) := initPowLoop (σ : ℤ) w 1 #[0] 1
  sieveOuter w w 1 arr₀ ops₀

/-- Array `#[0, prim_σ(1), ..., prim_σ(w)]` computed by the divisor-subtraction sieve. -/
def computePrimSieve (σ w : ℕ) : Array ℤ := (computePrimSieveRun σ w).1

/-- Exact step count of `computePrimSieveRun σ w`. -/
def computePrimSieveOps (σ w : ℕ) : ℕ := (computePrimSieveRun σ w).2

private lemma getD_push {arr : Array ℤ} {x : ℤ} {p : ℕ} (hp : p < arr.size + 1) :
    (arr.push x)[p]?.getD 0 = if p < arr.size then arr[p]?.getD 0 else x := by
  have hp' : p < (arr.push x).size := by simpa using hp
  rw [Array.getElem?_eq_getElem hp', Option.getD_some]
  by_cases hlt : p < arr.size
  · simp [hlt, Array.getElem_push_lt hlt]
  · have heq : p = arr.size := by omega
    subst heq; simp

private lemma getD_modify {arr : Array ℤ} {j p : ℕ} (hp : p < arr.size) (f : ℤ → ℤ) :
    (arr.modify j f)[p]?.getD 0 = if j = p then f (arr[p]?.getD 0) else arr[p]?.getD 0 := by
  have hp' : p < (arr.modify j f).size := by simpa using hp
  rw [Array.getElem?_eq_getElem hp', Array.getElem?_eq_getElem hp, Option.getD_some,
    Option.getD_some, Array.getElem_modify]

private lemma initPowLoop_spec (σ : ℤ) (rem : ℕ) (arr : Array ℤ) (ops : ℕ)
    (h0 : 0 < arr.size) (harr0 : arr[0]?.getD 0 = 0)
    (harr : ∀ p, 1 ≤ p → p < arr.size → arr[p]?.getD 0 = σ ^ p) :
    (initPowLoop σ rem (σ ^ (arr.size - 1)) arr ops).1.size = arr.size + rem ∧
      (initPowLoop σ rem (σ ^ (arr.size - 1)) arr ops).2 = ops + rem ∧
      ∀ p, p < arr.size + rem →
        (initPowLoop σ rem (σ ^ (arr.size - 1)) arr ops).1[p]?.getD 0 =
          if p = 0 then 0 else σ ^ p := by
  induction rem generalizing arr ops with
  | zero =>
    refine ⟨by simp [initPowLoop], by simp [initPowLoop], fun p hps ↦ ?_⟩
    simp only [initPowLoop]
    by_cases hp0 : p = 0
    · subst hp0; simp [harr0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp0]; exact harr p (by omega) (by omega)
  | succ rem ih =>
    have hpow : σ ^ (arr.size - 1) * σ = σ ^ arr.size := by rw [← pow_succ]; congr 1; omega
    let arr' := arr.push (σ ^ arr.size)
    have hsz' : arr'.size = arr.size + 1 := Array.size_push _
    have harr0' : arr'[0]?.getD 0 = 0 := by
      rw [getD_push (by omega), ite_eq_left_iff.mpr fun h ↦ absurd h0 h, harr0]
    have harr' : ∀ p, 1 ≤ p → p < arr'.size → arr'[p]?.getD 0 = σ ^ p := fun p hp hps ↦ by
      rw [getD_push (by omega)]
      by_cases hlt : p < arr.size
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact harr p hp hlt
      · have heq : p = arr.size := by omega
        subst heq; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    have hstep := ih arr' (ops + 1) (by omega) harr0' harr'
    rw [show arr'.size - 1 = arr.size by omega, hsz'] at hstep
    dsimp only [arr'] at hstep
    simp only [initPowLoop, hpow]
    exact ⟨by have := hstep.1; omega, by have := hstep.2.1; omega,
      fun p hp ↦ hstep.2.2 p (by omega)⟩

private lemma sieveInner_spec {i : ℕ} (hi : 1 ≤ i) (val : ℤ) (cnt m : ℕ) (arr : Array ℤ)
    (ops : ℕ) :
    (sieveInner i val cnt (m * i) arr ops).1.size = arr.size ∧
      (sieveInner i val cnt (m * i) arr ops).2 = ops + cnt ∧
      ∀ p < arr.size, (sieveInner i val cnt (m * i) arr ops).1[p]?.getD 0 =
        if p ∈ (Finset.Ico m (m + cnt)).image (· * i) then arr[p]?.getD 0 - val
        else arr[p]?.getD 0 := by
  induction cnt generalizing m arr ops with
  | zero => simp [sieveInner]
  | succ cnt ih =>
    have hnext : m * i + i = (m + 1) * i := by ring
    let arr' := arr.modify (m * i) (· - val)
    have hstep := ih (m + 1) arr' (ops + 1)
    dsimp only [arr'] at hstep
    simp only [sieveInner, hnext]
    refine ⟨hstep.1.trans Array.size_modify, by have := hstep.2.1; omega, fun p hp ↦ ?_⟩
    have hget := hstep.2.2 p (by simpa using hp)
    have himg : (Finset.Ico m (m + (cnt + 1))).image (· * i) =
        insert (m * i) ((Finset.Ico (m + 1) (m + 1 + cnt)).image (· * i)) := by
      rw [show Finset.Ico m (m + (cnt + 1)) = insert m (Finset.Ico (m + 1) (m + 1 + cnt)) by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.image_insert]
    rw [hget, himg, getD_modify hp]
    by_cases hpm : m * i = p
    · subst hpm
      have hnotMem : m * i ∉ (Finset.Ico (m + 1) (m + 1 + cnt)).image (· * i) := by
        rw [Finset.mem_image]; rintro ⟨t, ht, hti⟩
        have := Nat.mul_lt_mul_of_pos_right (Finset.mem_Ico.mp ht).1 hi; omega
      simp [Finset.mem_insert, hnotMem]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpm]
      simp only [Finset.mem_insert, Ne.symm hpm, false_or]

private lemma primCount_eq_pow_sub_properDivisors (σ : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    List.primCount σ p = (σ : ℤ) ^ p - ∑ d ∈ p.properDivisors, List.primCount σ d := by
  have hsum := List.sum_card_primitiveWords_divisors (α := Fin σ) (n := p) hp
  rw [Fintype.card_fin, ← Nat.insert_self_properDivisors (by omega),
    Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
  have hz : ((List.primitiveWords (Fin σ) p).card : ℤ) +
      ∑ d ∈ p.properDivisors, ((List.primitiveWords (Fin σ) d).card : ℤ) = (σ : ℤ) ^ p := by
    exact_mod_cast hsum
  have hp_prim : ((List.primitiveWords (Fin σ) p).card : ℤ) = List.primCount σ p := by
    have h := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := p) hp
    rwa [Fintype.card_fin] at h
  have hd_prim : ∑ d ∈ p.properDivisors, ((List.primitiveWords (Fin σ) d).card : ℤ) =
      ∑ d ∈ p.properDivisors, List.primCount σ d :=
    Finset.sum_congr rfl fun d hd ↦ by
      have h := List.card_primitiveWords_eq_primCount (α := Fin σ)
        (Nat.pos_of_mem_properDivisors hd)
      rwa [Fintype.card_fin] at h
  rw [hp_prim, hd_prim] at hz; linarith

private lemma sieve_filter_properDivisors {p m : ℕ} (hp : 1 ≤ p) (hm : p - 1 ≤ m) :
    (Finset.Icc 1 (min m (p - 1))).filter (· ∣ p) = p.properDivisors := by
  rw [Nat.min_eq_right hm]; ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_properDivisors]
  exact ⟨fun ⟨⟨_, h2⟩, hd⟩ ↦ ⟨hd, by omega⟩,
    fun ⟨hd, hlt⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hp, by omega⟩, hd⟩⟩

private lemma sieve_step_term {w i p : ℕ} (hi1 : 1 ≤ i) (hiw : i ≤ w) (hp1 : 1 ≤ p) (hpw : p ≤ w)
    (f : ℕ → ℤ) (base : ℤ) :
    (if p ∈ (Finset.Ico 2 (2 + (w / i - 1))).image (· * i) then
      (base - ∑ d ∈ (Finset.Icc 1 (min (i - 1) (p - 1))).filter (· ∣ p), f d) - f i
    else base - ∑ d ∈ (Finset.Icc 1 (min (i - 1) (p - 1))).filter (· ∣ p), f d) =
      base - ∑ d ∈ (Finset.Icc 1 (min i (p - 1))).filter (· ∣ p), f d := by
  by_cases hip : i ≤ p - 1
  · rw [Nat.min_eq_left (by omega : i - 1 ≤ p - 1), Nat.min_eq_left hip]
    by_cases hdvd : i ∣ p
    · rcases hdvd with ⟨t, hp_eq⟩
      have ht2 : 2 ≤ t := by
        rcases t with _ | _ | t
        · simp at hp_eq; omega
        · simp at hp_eq; omega
        · omega
      have htw : t ≤ w / i :=
        (Nat.le_div_iff_mul_le hi1).mpr (by rw [mul_comm, ← hp_eq]; exact hpw)
      have hmem : p ∈ (Finset.Ico 2 (2 + (w / i - 1))).image (· * i) :=
        Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht2, by omega⟩, by rw [hp_eq, mul_comm]⟩
      have hfilt : (Finset.Icc 1 i).filter (· ∣ p) =
          insert i ((Finset.Icc 1 (i - 1)).filter (· ∣ p)) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        exact ⟨fun ⟨⟨hd1, hdi⟩, hdp⟩ ↦
          (eq_or_lt_of_le hdi).imp id fun hlt ↦ ⟨⟨hd1, by omega⟩, hdp⟩,
          fun h ↦ h.elim (fun h ↦ by subst h; exact ⟨⟨hi1, le_rfl⟩, ⟨t, hp_eq⟩⟩)
            fun ⟨⟨hd1, hdi⟩, hdp⟩ ↦ ⟨⟨hd1, by omega⟩, hdp⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hfilt,
        Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]; ring
    · have hnot : p ∉ (Finset.Ico 2 (2 + (w / i - 1))).image (· * i) := by
        rw [Finset.mem_image]; rintro ⟨t, _, hpt⟩; exact hdvd ⟨t, by rw [← hpt, mul_comm]⟩
      have hfilt : (Finset.Icc 1 i).filter (· ∣ p) =
          (Finset.Icc 1 (i - 1)).filter (· ∣ p) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨hd1, hdi⟩, hdp⟩ ↦
          ⟨⟨hd1, by by_contra h; exact hdvd ((show d = i by omega) ▸ hdp)⟩, hdp⟩,
          fun ⟨⟨hd1, hdi⟩, hdp⟩ ↦ ⟨⟨hd1, by omega⟩, hdp⟩⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hfilt]
  · have hnot : p ∉ (Finset.Ico 2 (2 + (w / i - 1))).image (· * i) := by
      rw [Finset.mem_image]; rintro ⟨t, ht, hpt⟩
      have := hpt ▸ Nat.mul_le_mul_right i (Finset.mem_Ico.mp ht).1; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      show min (i - 1) (p - 1) = min i (p - 1) by omega]

private lemma sieveOuter_spec (σ w rem i : ℕ) (hi1 : 1 ≤ i) (hrem : i - 1 + rem = w)
    (arr : Array ℤ) (ops : ℕ) (hsz : arr.size = w + 1) (h0 : arr[0]?.getD 0 = 0)
    (hinv : ∀ p, 1 ≤ p → p ≤ w → arr[p]?.getD 0 = (σ : ℤ) ^ p -
      ∑ d ∈ (Finset.Icc 1 (min (i - 1) (p - 1))).filter (· ∣ p), List.primCount σ d) :
    (sieveOuter w rem i arr ops).1.size = w + 1 ∧
      (sieveOuter w rem i arr ops).2 = ops + ∑ j ∈ Finset.Icc i w, (w / j) ∧
      (sieveOuter w rem i arr ops).1[0]?.getD 0 = 0 ∧
      ∀ p, 1 ≤ p → p ≤ w → (sieveOuter w rem i arr ops).1[p]?.getD 0 = List.primCount σ p := by
  induction rem generalizing i arr ops with
  | zero =>
    rw [sieveOuter, Finset.Icc_eq_empty (by omega : ¬i ≤ w), Finset.sum_empty, add_zero]
    refine ⟨hsz, rfl, h0, fun p hp1 hpw ↦ ?_⟩
    rw [hinv p hp1 hpw, sieve_filter_properDivisors hp1 (by omega),
      primCount_eq_pow_sub_properDivisors σ hp1]
  | succ rem ih =>
    have hiw : i ≤ w := by omega
    have hval_eq : arr[i]?.getD 0 = List.primCount σ i := by
      rw [hinv i hi1 hiw, sieve_filter_properDivisors hi1 le_rfl,
        primCount_eq_pow_sub_properDivisors σ hi1]
    have hinner := sieveInner_spec hi1 (arr[i]?.getD 0) (w / i - 1) 2 arr (ops + 1)
    generalize hRes : sieveInner i (arr[i]?.getD 0) (w / i - 1) (2 * i) arr (ops + 1) = res₁
      at hinner
    have hdiv_pos : 1 ≤ w / i := Nat.div_pos hiw hi1
    have h0' : res₁.1[0]?.getD 0 = 0 := by
      rw [hinner.2.2 0 (by omega), ite_eq_right_iff.mpr, h0]
      intro hmem; rw [Finset.mem_image] at hmem; rcases hmem with ⟨t, ht, ht0⟩
      have : 2 ≤ t * i := le_trans (by omega : 2 ≤ 2 * 1)
        (Nat.mul_le_mul (Finset.mem_Ico.mp ht).1 hi1)
      omega
    have hinv' : ∀ p, 1 ≤ p → p ≤ w → res₁.1[p]?.getD 0 = (σ : ℤ) ^ p -
        ∑ d ∈ (Finset.Icc 1 (min i (p - 1))).filter (· ∣ p), List.primCount σ d :=
      fun p hp1 hpw ↦ by
        rw [hinner.2.2 p (by omega), hinv p hp1 hpw, hval_eq]
        exact sieve_step_term hi1 hiw hp1 hpw (List.primCount σ) ((σ : ℤ) ^ p)
    have hstep := ih (i + 1) (by omega) (by omega) res₁.1 res₁.2 (hinner.1.trans hsz) h0'
      (by simpa only [Nat.add_sub_cancel] using hinv')
    have hsum_split : ∑ j ∈ Finset.Icc i w, (w / j) =
        w / i + ∑ j ∈ Finset.Icc (i + 1) w, (w / j) := by
      rw [show Finset.Icc i w = insert i (Finset.Icc (i + 1) w) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    rw [sieveOuter]; dsimp only; rw [hRes, hsum_split]
    exact ⟨hstep.1, by have := hinner.2.1; have := hstep.2.1; omega, hstep.2.2.1, hstep.2.2.2⟩

private lemma computePrimSieveRun_spec (σ w : ℕ) :
    (computePrimSieve σ w).size = w + 1 ∧
      computePrimSieveOps σ w = (w + 1) + ∑ i ∈ Finset.Icc 1 w, (w / i) ∧
      ∀ p ≤ w, (computePrimSieve σ w)[p]?.getD 0 = List.primCount σ p := by
  have hinit := initPowLoop_spec (σ : ℤ) w #[0] 1 (by decide) rfl
    (fun q hq hqs ↦ by simp at hqs; omega)
  have h1 : (#[0] : Array ℤ).size = 1 := rfl
  rw [h1, Nat.sub_self, pow_zero] at hinit
  have hout := sieveOuter_spec σ w w 1 le_rfl (by omega)
    (initPowLoop (σ : ℤ) w 1 #[0] 1).1 (initPowLoop (σ : ℤ) w 1 #[0] 1).2
    (by have := hinit.1; omega) (hinit.2.2 0 (by omega))
    (fun q hq1 hqw ↦ by
      have hq := hinit.2.2 q (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hq; simpa using hq)
  refine ⟨hout.1, by change (sieveOuter _ _ _ _ _).2 = _; rw [hout.2.1, hinit.2.1]; omega,
    fun p hp ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simpa [computePrimSieve, computePrimSieveRun] using hout.2.2.1
  · exact hout.2.2.2 p hp_pos hp

/-- Size of `computePrimSieve σ w` is `w + 1`. -/
@[simp]
theorem size_computePrimSieve (σ w : ℕ) : (computePrimSieve σ w).size = w + 1 :=
  (computePrimSieveRun_spec σ w).1

/-- Every entry `(computePrimSieve σ w)[p]` (`p ≤ w`) equals `List.primCount σ p`. -/
theorem getElem_computePrimSieve (σ w : ℕ) {p : ℕ} (hp : p ≤ w) :
    (computePrimSieve σ w)[p]'(by rw [size_computePrimSieve]; omega) = List.primCount σ p := by
  have h := (computePrimSieveRun_spec σ w).2.2 p hp
  rwa [Array.getElem?_eq_getElem (by rw [size_computePrimSieve]; omega), Option.getD_some] at h

/-- Exact step-count formula for `computePrimSieveOps σ w`: `(w + 1) + ∑ i ∈ Icc 1 w, (w / i)`. -/
theorem computePrimSieveOps_eq (σ w : ℕ) :
    computePrimSieveOps σ w = (w + 1) + ∑ i ∈ Finset.Icc 1 w, (w / i) :=
  (computePrimSieveRun_spec σ w).2.1

private lemma sum_div_le_mul_log (w : ℕ) :
    ∑ i ∈ Finset.Icc 1 w, (w / i) ≤ w * (Nat.log 2 w + 1) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · let R := Finset.range (Nat.log 2 w + 1)
    let F : ℕ → Finset ℕ := fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))
    have hdisj : (R : Set ℕ).PairwiseDisjoint F := fun j₁ _ j₂ _ hne ↦ by
      simp only [Function.onFun, Finset.disjoint_left, F, Finset.mem_Ico]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt; omega
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt; omega
    have hsub : Finset.Icc 1 w ⊆ R.biUnion F := fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hiw⟩
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 i,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hiw)),
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by decide) i⟩⟩
    have hblock : ∀ j ∈ R, ∑ i ∈ F j, (w / i) ≤ w := fun j _ ↦
      calc ∑ i ∈ F j, (w / i)
          ≤ ∑ _i ∈ F j, (w / 2 ^ j) := Finset.sum_le_sum fun i hi ↦
            Nat.div_le_div_left (Finset.mem_Ico.mp hi).1 (pow_pos (by decide) j)
        _ = 2 ^ j * (w / 2 ^ j) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, pow_succ',
              show 2 * 2 ^ j - 2 ^ j = 2 ^ j by omega]
        _ ≤ w := Nat.mul_div_le w (2 ^ j)
    calc ∑ i ∈ Finset.Icc 1 w, (w / i)
        ≤ ∑ i ∈ R.biUnion F, (w / i) := Finset.sum_le_sum_of_subset hsub
      _ = ∑ j ∈ R, ∑ i ∈ F j, (w / i) := Finset.sum_biUnion hdisj
      _ ≤ ∑ _j ∈ R, w := Finset.sum_le_sum hblock
      _ = w * (Nat.log 2 w + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- Explicit $O(w \log w)$ step bound for `computePrimSieveOps σ w` when $1 \le w$:
`computePrimSieveOps σ w ≤ 3 * w * (Nat.log 2 w + 1)`. -/
theorem computePrimSieveOps_le (σ : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    computePrimSieveOps σ w ≤ 3 * w * (Nat.log 2 w + 1) := by
  rw [computePrimSieveOps_eq]
  have hw_le : w + 1 ≤ 2 * w * (Nat.log 2 w + 1) :=
    calc w + 1 ≤ 2 * w * 1 := by omega
      _ ≤ 2 * w * (Nat.log 2 w + 1) := Nat.mul_le_mul_left _ (Nat.le_add_left 1 _)
  calc (w + 1) + ∑ i ∈ Finset.Icc 1 w, (w / i)
      ≤ 2 * w * (Nat.log 2 w + 1) + w * (Nat.log 2 w + 1) :=
        Nat.add_le_add hw_le (sum_div_le_mul_log w)
    _ = 3 * w * (Nat.log 2 w + 1) := by ring

private def devLinearLoop (σq c₁ c₀ : ℚ) (prims : Array ℤ) :
    ℕ → ℕ → ℚ → ℚ → ℚ → ℚ → ℕ → (ℚ × ℚ) × ℕ
  | 0, _, _, _, acc, lastR, ops => ((acc, lastR), ops)
  | rem + 1, t, A, B, acc, _, ops =>
    let pt : ℚ := ((prims[t]?.getD 0 : ℤ) : ℚ)
    let acc' : ℚ := acc + (1 / (t : ℚ)) * (pt + (c₁ * B + c₀ * A))
    let Atilde : ℚ := A + pt
    let lastR' : ℚ := Atilde + (1 - 1 / σq) * B
    let A' : ℚ := σq * Atilde
    devLinearLoop σq c₁ c₀ prims rem (t + 1) A' (σq * B + A') acc' lastR' (ops + 1)

/-- Single-pass $O(w)$ prefix-sum evaluation of `devFormula σ w` from `prims`, paired with its
exact step count. -/
def computeDevLinearRun (σ w : ℕ) (prims : Array ℤ) : ℚ × ℕ :=
  let σq : ℚ := (σ : ℚ)
  let res := devLinearLoop σq (2 - 4 / σq + 2 / σq ^ 2) (1 + 1 / σq - 2 / σq ^ 2)
    prims w 1 0 0 0 0 1
  (res.1.1 - (2 / ((w : ℚ) + 1)) * res.1.2, res.2 + 1)

/-- Value computed by `computeDevLinearRun σ w prims`. -/
def computeDevLinear (σ w : ℕ) (prims : Array ℤ) : ℚ := (computeDevLinearRun σ w prims).1

/-- Exact step count of `computeDevLinearRun σ w prims`. -/
def computeDevLinearOps (σ w : ℕ) (prims : Array ℤ) : ℕ := (computeDevLinearRun σ w prims).2

private def devPrefixA (σ m : ℕ) : ℚ :=
  ∑ p ∈ Finset.Icc 1 (m - 1), (List.primCount σ p : ℚ) * (σ : ℚ) ^ (m - p)

private def devPrefixB (σ m : ℕ) : ℚ :=
  ∑ p ∈ Finset.Icc 1 (m - 1), ((m : ℚ) - (p : ℚ)) * (List.primCount σ p : ℚ) * (σ : ℚ) ^ (m - p)

private def devPrefixAcc (σ m : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℚ)) * ((List.primCount σ j : ℚ) +
    ∑ p ∈ Finset.Icc 1 (j - 1), (List.primCount σ p : ℚ) * (σ : ℚ) ^ (j - p) *
      (2 * (j : ℚ) - 2 * (p : ℚ) + 1 - (4 * (j : ℚ) - 4 * (p : ℚ) - 1) / (σ : ℚ) +
        (2 * (j : ℚ) - 2 * (p : ℚ) - 2) / (σ : ℚ) ^ 2))

private def devPrefixR (σ m : ℕ) : ℚ :=
  ∑ p ∈ Finset.Icc 1 m, (List.primCount σ p : ℚ) * (σ : ℚ) ^ (m - p) *
    ((m : ℚ) - (p : ℚ) + 1 - ((m : ℚ) - (p : ℚ)) / (σ : ℚ))

private lemma devLinearLoop_ops (σq c₁ c₀ : ℚ) (prims : Array ℤ)
    (rem t : ℕ) (A B acc lastR : ℚ) (ops : ℕ) :
    (devLinearLoop σq c₁ c₀ prims rem t A B acc lastR ops).2 = ops + rem := by
  induction rem generalizing t A B acc lastR ops with
  | zero => simp [devLinearLoop]
  | succ rem ih => simp only [devLinearLoop]; rw [ih]; omega

private lemma devLinearLoop_spec (σ w rem t : ℕ) (ht1 : 1 ≤ t) (hrem : t - 1 + rem = w)
    (prims : Array ℤ) (hprims : ∀ p ≤ w, prims[p]?.getD 0 = List.primCount σ p) (ops : ℕ) :
    (devLinearLoop (σ : ℚ) (2 - 4 / (σ : ℚ) + 2 / (σ : ℚ) ^ 2)
      (1 + 1 / (σ : ℚ) - 2 / (σ : ℚ) ^ 2) prims rem t (devPrefixA σ t) (devPrefixB σ t)
      (devPrefixAcc σ (t - 1)) (devPrefixR σ (t - 1)) ops).1 =
        (devPrefixAcc σ w, devPrefixR σ w) := by
  induction rem generalizing t ops with
  | zero => simp [devLinearLoop, show t - 1 = w by omega]
  | succ rem ih =>
    have htw : t ≤ w := by omega
    have hpt : ((prims[t]?.getD 0 : ℤ) : ℚ) = (List.primCount σ t : ℚ) := by rw [hprims t htw]
    have hins : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hSt : (2 - 4 / (σ : ℚ) + 2 / (σ : ℚ) ^ 2) * devPrefixB σ t +
        (1 + 1 / (σ : ℚ) - 2 / (σ : ℚ) ^ 2) * devPrefixA σ t =
        ∑ p ∈ Finset.Icc 1 (t - 1), (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t - p) *
          (2 * (t : ℚ) - 2 * (p : ℚ) + 1 - (4 * (t : ℚ) - 4 * (p : ℚ) - 1) / (σ : ℚ) +
            (2 * (t : ℚ) - 2 * (p : ℚ) - 2) / (σ : ℚ) ^ 2) := by
      simp only [devPrefixB, devPrefixA, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hacc' : devPrefixAcc σ (t - 1) + (1 / (t : ℚ)) * ((List.primCount σ t : ℚ) +
        ((2 - 4 / (σ : ℚ) + 2 / (σ : ℚ) ^ 2) * devPrefixB σ t +
          (1 + 1 / (σ : ℚ) - 2 / (σ : ℚ) ^ 2) * devPrefixA σ t)) = devPrefixAcc σ t := by
      rw [hSt]; simp only [devPrefixAcc]; rw [hins, Finset.sum_insert (by simp; omega)]; ring
    have hAtilde : devPrefixA σ t + (List.primCount σ t : ℚ) =
        ∑ p ∈ Finset.Icc 1 t, (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t - p) := by
      rw [hins, Finset.sum_insert (by simp; omega)]
      simp only [devPrefixA, Nat.sub_self, pow_zero, mul_one]; ring
    have hBtilde : devPrefixB σ t =
        ∑ p ∈ Finset.Icc 1 t, ((t : ℚ) - (p : ℚ)) * (List.primCount σ p : ℚ) *
          (σ : ℚ) ^ (t - p) := by
      rw [hins, Finset.sum_insert (by simp; omega)]; simp [devPrefixB]
    have hR' : (devPrefixA σ t + (List.primCount σ t : ℚ)) +
        (1 - 1 / (σ : ℚ)) * devPrefixB σ t = devPrefixR σ t := by
      rw [hAtilde, hBtilde, Finset.mul_sum, ← Finset.sum_add_distrib, devPrefixR]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hA' : (σ : ℚ) * (devPrefixA σ t + (List.primCount σ t : ℚ)) = devPrefixA σ (t + 1) := by
      rw [hAtilde, Finset.mul_sum, devPrefixA, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpow : (σ : ℚ) * (σ : ℚ) ^ (t - p) = (σ : ℚ) ^ (t + 1 - p) := by
        rw [mul_comm, ← pow_succ]; congr 1; have := (Finset.mem_Icc.mp hp).2; omega
      calc (σ : ℚ) * ((List.primCount σ p : ℚ) * (σ : ℚ) ^ (t - p))
          = (List.primCount σ p : ℚ) * ((σ : ℚ) * (σ : ℚ) ^ (t - p)) := by ring
        _ = (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t + 1 - p) := by rw [hpow]
    have hB' : (σ : ℚ) * devPrefixB σ t + devPrefixA σ (t + 1) = devPrefixB σ (t + 1) := by
      rw [hBtilde, Finset.mul_sum, devPrefixA, devPrefixB, Nat.add_sub_cancel,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpow : (σ : ℚ) * (σ : ℚ) ^ (t - p) = (σ : ℚ) ^ (t + 1 - p) := by
        rw [mul_comm, ← pow_succ]; congr 1; have := (Finset.mem_Icc.mp hp).2; omega
      push_cast
      calc (σ : ℚ) * (((t : ℚ) - (p : ℚ)) * (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t - p)) +
            (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t + 1 - p)
          = ((t : ℚ) - (p : ℚ)) * (List.primCount σ p : ℚ) * ((σ : ℚ) * (σ : ℚ) ^ (t - p)) +
            (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t + 1 - p) := by ring
        _ = ((t : ℚ) + 1 - (p : ℚ)) * (List.primCount σ p : ℚ) * (σ : ℚ) ^ (t + 1 - p) := by
            rw [hpow]; ring
    have hstep := ih (t + 1) (by omega) (by omega) (ops + 1)
    rw [Nat.add_sub_cancel] at hstep
    rw [devLinearLoop, hpt, hacc', hR', hA', hB']; exact hstep

/-- Exact correctness of `computeDevLinear`: on `computePrimSieve σ w`, it returns `devFormula σ w`
for all `σ, w : ℕ`. -/
theorem computeDevLinear_eq_devFormula (σ w : ℕ) :
    computeDevLinear σ w (computePrimSieve σ w) = devFormula σ w := by
  have hspec := devLinearLoop_spec σ w w 1 le_rfl (by omega) (computePrimSieve σ w)
    (computePrimSieveRun_spec σ w).2.2 1
  simp only [Nat.sub_self, show devPrefixA σ 1 = 0 by simp [devPrefixA],
    show devPrefixB σ 1 = 0 by simp [devPrefixB],
    show devPrefixAcc σ 0 = 0 by simp [devPrefixAcc],
    show devPrefixR σ 0 = 0 by simp [devPrefixR]] at hspec
  simp only [computeDevLinear, computeDevLinearRun]
  rw [hspec, devFormula_def, devPrefixAcc, devPrefixR]

/-- Exact linear step count of `computeDevLinearOps σ w prims`: `w + 2` operations. -/
@[simp]
theorem computeDevLinearOps_eq (σ w : ℕ) (prims : Array ℤ) :
    computeDevLinearOps σ w prims = w + 2 := by
  simp only [computeDevLinearOps, computeDevLinearRun]; rw [devLinearLoop_ops]; omega

/-- Combined divisor-sieve + prefix-sum algorithm computing $\mathcal{DR}_\sigma(k, w)$ in the
short-window regime $w \le k$, paired with its total step count. -/
def computeRandDensitySmallWRun (σ k w : ℕ) : ℚ × ℕ :=
  let (prims, ops₁) := computePrimSieveRun σ w
  let (dev, ops₂) := computeDevLinearRun σ w prims
  (2 / ((w : ℚ) + 1) + dev / (σ : ℚ) ^ (w + k), ops₁ + ops₂ + 1)

/-- Expected density computed by `computeRandDensitySmallWRun σ k w`. -/
def computeRandDensitySmallW (σ k w : ℕ) : ℚ := (computeRandDensitySmallWRun σ k w).1

/-- Total step count of `computeRandDensitySmallWRun σ k w`. -/
def computeRandDensitySmallWOps (σ k w : ℕ) : ℕ := (computeRandDensitySmallWRun σ k w).2

/-- Correctness of `computeRandDensitySmallW`: for $1 \le \sigma$ and $1 \le w \le k$,
`computeRandDensitySmallW σ k w = randDensity σ k w`. -/
theorem computeRandDensitySmallW_eq_randDensity {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w)
    (hwk : w ≤ k) : computeRandDensitySmallW σ k w = randDensity σ k w := by
  change 2 / ((w : ℚ) + 1) + computeDevLinear σ w (computePrimSieve σ w) / (σ : ℚ) ^ (w + k) = _
  rw [computeDevLinear_eq_devFormula, randDensity_eq_smallW_formula hσ hw hwk]

/-- Complete independence of `computeRandDensitySmallWOps σ k w` from both $\sigma$ and $k$. -/
theorem computeRandDensitySmallWOps_indep (σ₁ σ₂ k₁ k₂ w : ℕ) :
    computeRandDensitySmallWOps σ₁ k₁ w = computeRandDensitySmallWOps σ₂ k₂ w := by
  change computePrimSieveOps σ₁ w + computeDevLinearOps σ₁ w (computePrimSieve σ₁ w) + 1 =
    computePrimSieveOps σ₂ w + computeDevLinearOps σ₂ w (computePrimSieve σ₂ w) + 1
  rw [computePrimSieveOps_eq, computePrimSieveOps_eq, computeDevLinearOps_eq,
    computeDevLinearOps_eq]

/-- Explicit $O(w \log w)$ operation bound for `computeRandDensitySmallWOps σ k w` when $1 \le w$,
uniform in $\sigma$ and $k$: `computeRandDensitySmallWOps σ k w ≤ 7 * w * (Nat.log 2 w + 1)`. -/
theorem computeRandDensitySmallWOps_le (σ k : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    computeRandDensitySmallWOps σ k w ≤ 7 * w * (Nat.log 2 w + 1) := by
  change computePrimSieveOps σ w + computeDevLinearOps σ w (computePrimSieve σ w) + 1 ≤ _
  have h1 := computePrimSieveOps_le σ hw
  rw [computeDevLinearOps_eq]
  have h2 : w + 3 ≤ 4 * w * (Nat.log 2 w + 1) :=
    calc w + 3 ≤ 4 * w * 1 := by omega
      _ ≤ 4 * w * (Nat.log 2 w + 1) := Nat.mul_le_mul_left _ (Nat.le_add_left 1 _)
  calc computePrimSieveOps σ w + (w + 2) + 1
      = computePrimSieveOps σ w + (w + 3) := by omega
    _ ≤ 3 * w * (Nat.log 2 w + 1) + 4 * w * (Nat.log 2 w + 1) := Nat.add_le_add h1 h2
    _ = 7 * w * (Nat.log 2 w + 1) := by ring

/-- Asymptotic $O(w \log w)$ bound on `computeRandDensitySmallWOps σ k w` as $w \to \infty$,
independent of $\sigma$ and $k$. -/
theorem computeRandDensitySmallWOps_isBigO_mul_log (σ k : ℕ) :
    (fun w : ℕ ↦ ((computeRandDensitySmallWOps σ k w : ℕ) : ℝ)) =O[Filter.atTop]
      (fun w : ℕ ↦ (w : ℝ) * (Nat.log 2 w : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 14 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with w hw
  have hlog1 : 1 ≤ Nat.log 2 w := Nat.log_pos (by decide) hw
  have hbound : computeRandDensitySmallWOps σ k w ≤ 14 * (w * Nat.log 2 w) :=
    calc computeRandDensitySmallWOps σ k w
        ≤ 7 * w * (Nat.log 2 w + 1) := computeRandDensitySmallWOps_le σ k (by omega)
      _ ≤ 7 * w * (2 * Nat.log 2 w) := Nat.mul_le_mul_left _ (by omega)
      _ = 14 * (w * Nat.log 2 w) := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hbound

/-- Asymptotic $O(w^2)$ bound on `computeRandDensitySmallWOps σ k w` as $w \to \infty$,
independent of $\sigma$ and $k$. -/
theorem computeRandDensitySmallWOps_isBigO_sq (σ k : ℕ) :
    (fun w : ℕ ↦ ((computeRandDensitySmallWOps σ k w : ℕ) : ℝ)) =O[Filter.atTop]
      (fun w : ℕ ↦ (w : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 14 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with w hw
  have hlt : Nat.log 2 w < w := Nat.log_lt_self 2 (by omega)
  have hbound : computeRandDensitySmallWOps σ k w ≤ 14 * w ^ 2 :=
    calc computeRandDensitySmallWOps σ k w
        ≤ 7 * w * (Nat.log 2 w + 1) := computeRandDensitySmallWOps_le σ k hw
      _ ≤ 7 * w * (2 * w) := Nat.mul_le_mul_left _ (by omega)
      _ = 14 * w ^ 2 := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hbound

end FastSmallWAlgorithm

section Witnesses

/-- Concrete evaluation at $\sigma = 2, w = 2$: `devFormula 2 2 = 2 / 3`. -/
theorem devFormula_two_two : devFormula 2 2 = 2 / 3 := by
  rw [devFormula_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.sum_empty,
    Finset.Icc_self, Finset.sum_singleton, List.primCount_one,
    List.primCount_prime 2 Nat.prime_two]
  norm_num

/-- Concrete evaluation at $\sigma = 2, k = 2, w = 2$: `deviation 2 2 2 = 2 / 3`, and both
`randDensity 2 2 2` and `computeRandDensitySmallW 2 2 2` equal `17 / 24`. -/
theorem randDensity_two_two_two :
    deviation 2 2 2 = 2 / 3 ∧
      randDensity 2 2 2 = 17 / 24 ∧
      computeRandDensitySmallW 2 2 2 = 17 / 24 := by
  have hdev : deviation 2 2 2 = 2 / 3 := by
    rw [deviation_eq_devFormula (by decide) (by decide), devFormula_two_two]
  have hrand : randDensity 2 2 2 = 17 / 24 := by
    rw [randDensity_eq_smallW_formula (by decide) (by decide) (by decide), devFormula_two_two]
    norm_num
  have hcomp : computeRandDensitySmallW 2 2 2 = 17 / 24 := by
    rw [computeRandDensitySmallW_eq_randDensity (by decide) (by decide) (by decide), hrand]
  exact ⟨hdev, hrand, hcomp⟩

end Witnesses

end Papers.arxiv_2410_16968
