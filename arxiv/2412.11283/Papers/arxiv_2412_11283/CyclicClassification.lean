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

public import Papers.arxiv_2412_11283.CyclicAutomorphisms
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Kaibel–Wassmer Classification of Cyclic Polytope Automorphisms (`thm:cyclaut`)

Section 3 (`thm:cyclaut`, L381–394) of Felix Lotter and Rosa Preiß, *Cyclic polytopes through
the lens of iterated integrals* (`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `cyclicPolytopeAutSimplexEquiv`, `cyclicPolytopeAutEvenSuccEquiv`,
  `cyclicPolytopeAutOddSuccEquiv`, `cyclicPolytopeAutEvenGeEquiv`,
  `cyclicPolytopeAutOddGeEquiv`: case-by-case `MulEquiv` identifications of `cyclicPolytopeAut`.
- `thm_cyclaut`: full Kaibel–Wassmer classification of `CombAut P` for `2 ≤ d` and `d + 1 ≤ n`.

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 381–394 (`thm:cyclaut`).

## Formalization Notes

`thm:cyclaut` requires `2 ≤ d`: for `d = 0, n ≥ 2` (`CombAut {0} = 1`) and `d = 1, n ≥ 4`
(`|CombAut P| = 2`), the classification table fails; see `README.md#formalization-notes` §10
and `Papers/arxiv_2412_11283/LowDimErrata.lean`.
-/

public section

namespace Papers.arxiv_2412_11283

open Set

private lemma perm_inv_eq_pow_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ⁻¹ = σ ^ (orderOf σ - 1) := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]

private lemma perm_pres_iff {n : ℕ} {P : Finset (Fin n) → Prop} (σ : Equiv.Perm (Fin n))
    (hP : ∀ I, P I → P (I.image σ)) (I : Finset (Fin n)) : P (I.image σ) ↔ P I := by
  refine ⟨fun h ↦ ?_, hP I⟩
  have hp (k : ℕ) : P ((I.image σ).image (⇑(σ ^ k))) := Nat.rec (by simpa using h) (fun _ ih ↦
    by simpa only [pow_succ', Equiv.Perm.coe_mul, ← Finset.image_image] using hP _ ih) k
  simpa only [← perm_inv_eq_pow_pred, Finset.image_image, ← Equiv.Perm.coe_mul, inv_mul_cancel,
    Equiv.Perm.coe_one, Finset.image_id] using hp (orderOf σ - 1)

private lemma card_univ_sdiff {N : ℕ} (S : Finset (Fin N)) :
    (Finset.univ \ S).card = N - S.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private lemma card_img {α β : Type*} [DecidableEq β] (I : Finset α) {f : α → β}
    (hf : Function.Injective f) : (I.image f).card = I.card :=
  Finset.card_image_of_injective I hf

private lemma notMem_image_perm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (I : Finset α)
    {j : α} (hj : j ∉ I.image σ) : σ⁻¹ j ∉ I :=
  fun h ↦ hj (Finset.mem_image.mpr ⟨_, h, by simp⟩)

private lemma notMem_image_rev {n : ℕ} {I : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ I.image Fin.revPerm) : Fin.revPerm j ∉ I :=
  fun h ↦ hj (Finset.mem_image.mpr ⟨_, h, by simp⟩)

private def blk (n a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun i ↦ a ≤ i.1 ∧ i.1 < b

private lemma mem_blk {n a b : ℕ} {i : Fin n} : i ∈ blk n a b ↔ a ≤ i.1 ∧ i.1 < b := by
  simp [blk]

private lemma card_blk {n a b : ℕ} (hb : b ≤ n) : (blk n a b).card = b - a := by
  rw [show blk n a b = (Finset.Ico a b).attach.image
      fun t ↦ ⟨t.1, lt_of_lt_of_le (Finset.mem_Ico.mp t.2).2 hb⟩ from by
    ext i; simp only [mem_blk, Finset.mem_image, Finset.mem_attach, Subtype.exists,
      Finset.mem_Ico, true_and]
    exact ⟨fun hm ↦ ⟨i.1, hm, Fin.ext rfl⟩, fun ⟨_, hm, hmi⟩ ↦ hmi ▸ hm⟩,
    card_img _ fun _ _ h ↦ Subtype.ext (Fin.mk.inj h), Finset.card_attach, Nat.card_Ico]

private lemma disjoint_blk {n a b c d' : ℕ} (h : b ≤ c) : Disjoint (blk n a b) (blk n c d') :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_blk] at h1 h2; omega

private lemma even_filter_gt_blk {n a b : ℕ} (he : Even (b - a)) (hb : b ≤ n)
    {j : Fin n} (hj : j ∉ blk n a b) : Even ((blk n a b).filter (j < ·)).card := by
  rw [mem_blk, not_and, not_lt] at hj
  rcases Nat.lt_or_ge j.1 a with h | h
  · rw [Finset.filter_true_of_mem fun i hi ↦ Fin.lt_def.mpr (by rw [mem_blk] at hi; omega),
      card_blk hb]; exact he
  · rw [Finset.filter_eq_empty_iff.mpr fun i hi h' ↦ not_le_of_gt (Fin.lt_def.mp h')
      (by rw [mem_blk] at hi; omega), Finset.card_empty]; exact Even.zero

private lemma card_filter_lt_add_gt {n : ℕ} (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) :
    (S.filter (· < x)).card + (S.filter (x < ·)).card = S.card := by
  have h := congrArg Finset.card (show S = S.filter (· < x) ∪ S.filter (x < ·) from by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hk ↦ (lt_trichotomy k x).elim (fun h ↦ Or.inl ⟨hk, h⟩)
      (fun h ↦ h.elim (fun he ↦ absurd hk (he ▸ hx)) fun h ↦ Or.inr ⟨hk, h⟩),
      fun h ↦ h.elim And.left And.left⟩)
  rw [Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)] at h; exact h.symm

private lemma card_filter_gt_rev {n : ℕ} (I : Finset (Fin n)) {j : Fin n}
    (hj : j ∉ I.image Fin.revPerm) :
    ((I.image Fin.revPerm).filter (j < ·)).card + (I.filter (Fin.revPerm j < ·)).card = I.card := by
  rw [show (I.image Fin.revPerm).filter (j < ·) =
      (I.filter (· < Fin.revPerm j)).image Fin.revPerm from by
    ext i; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨k, hk, hki⟩, hjk⟩ ↦ ⟨k, ⟨hk, Fin.rev_lt_rev.mp (by simpa [← hki] using hjk)⟩,
      hki⟩, fun ⟨k, ⟨hk, hl⟩, hki⟩ ↦ ⟨⟨k, hk, hki⟩, hki ▸ by simpa using Fin.rev_lt_rev.mpr hl⟩⟩,
    card_img _ Fin.revPerm.injective]; exact card_filter_lt_add_gt I (notMem_image_rev hj)

private lemma card_filter_gt_image_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] {f : α → β} (hf : StrictMono f) (S : Finset α) (j : α) :
    ((S.image f).filter (f j < ·)).card = (S.filter (j < ·)).card := by
  classical
  rw [show (S.image f).filter (f j < ·) = (S.filter (j < ·)).image f from by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨by rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, hf.lt_iff_lt.mp h⟩, rfl⟩,
      by rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hf h⟩⟩, card_img _ hf.injective]

private lemma card_univ_filter_gt {N : ℕ} (y : Fin N) :
    (Finset.univ.filter (y < ·)).card = N - (y.1 + 1) := by
  rw [show Finset.univ.filter (y < ·) = blk N (y.1 + 1) N from by
    ext i; simp only [mem_blk, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega,
    card_blk le_rfl]

private lemma filter_gt_last {n : ℕ} (S : Finset (Fin n)) (hn : 1 ≤ n) :
    S.filter ((⟨n - 1, by omega⟩ : Fin n) < ·) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun i _ h ↦ not_le_of_gt (Fin.lt_def.mp h) (Nat.le_pred_of_lt i.2)

private lemma filter_gt_zero {n : ℕ} (S : Finset (Fin n)) (hn : 1 ≤ n)
    (h0 : (⟨0, hn⟩ : Fin n) ∉ S) : S.filter ((⟨0, hn⟩ : Fin n) < ·) = S :=
  Finset.filter_true_of_mem fun i hi ↦
    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ h0 ((Fin.ext h : i = ⟨0, hn⟩) ▸ hi))

private lemma revPerm_zero {n : ℕ} (hn : 1 ≤ n) :
    Fin.revPerm (⟨0, hn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)

private lemma revPerm_last {n : ℕ} (hn : 1 ≤ n) :
    Fin.revPerm (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp; omega)

/-! ### 4. Kaibel–Wassmer classification of `cyclicPolytopeAut d n` (`thm:cyclaut`) -/
section KaibelWassmer

/-- For `n = d + 1`, every permutation preserves `GaleEvenness d (d + 1)`. -/
def cyclicPolytopeAutSimplexEquiv (d : ℕ) :
    cyclicPolytopeAut d (d + 1) ≃* Equiv.Perm (Fin (d + 1)) where
  toFun σ := σ.1
  invFun σ := ⟨σ, mem_cyclicPolytopeAut_iff.mpr fun I hI ↦ galeEvenness_iff.mpr
    ⟨by rw [Finset.card_image_of_injective _ σ.injective, (galeEvenness_iff.mp hI).1],
      fun j₁ hj₁ j₂ hj₂ ↦ by
        have hc : (Finset.univ \ I.image σ).card ≤ 1 := by
          rw [card_univ_sdiff, Finset.card_image_of_injective _ σ.injective,
            (galeEvenness_iff.mp hI).1]; omega
        obtain rfl := Finset.card_le_one.mp hc j₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₁⟩)
          j₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₂⟩); rfl⟩⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := rfl; map_mul' _ _ := rfl

private lemma card_sdiff_pair_filter_gt {N : ℕ} {a b : Fin N} (hab : a < b) :
    ((Finset.univ \ {a, b} : Finset (Fin N)).filter (a < ·)).card = N - a.1 - 2 ∧
      ((Finset.univ \ {a, b} : Finset (Fin N)).filter (b < ·)).card = N - b.1 - 1 := by
  have hb : (Finset.univ \ {a, b}).filter (b < ·) = Finset.univ.filter (b < ·) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and]
    exact ⟨And.right, fun h ↦ ⟨not_or.mpr ⟨(hab.trans h).ne', h.ne'⟩, h⟩⟩
  have ha : Finset.univ.filter (a < ·) = insert b ((Finset.univ \ {a, b}).filter (a < ·)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_singleton, true_and]
    exact ⟨fun h ↦ (eq_or_ne i b).elim Or.inl fun hib ↦ Or.inr ⟨not_or.mpr ⟨h.ne', hib⟩, h⟩,
      fun h ↦ h.elim (· ▸ hab) And.right⟩
  have huc := congrArg Finset.card ha
  rw [Finset.card_insert_of_notMem (by simp), card_univ_filter_gt a] at huc
  rw [hb, card_univ_filter_gt b]; have := b.2; omega

private lemma image_univ_sdiff_pair {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b : Fin N) :
    (Finset.univ \ {a, b}).image σ = Finset.univ \ {σ a, σ b} := by
  ext z; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    Finset.mem_singleton, true_and]
  exact ⟨fun ⟨w, hw, hwz⟩ h ↦ hw (h.elim (fun h1 ↦ Or.inl (σ.injective (hwz.trans h1)))
      (fun h2 ↦ Or.inr (σ.injective (hwz.trans h2)))),
    fun hz ↦ ⟨σ⁻¹ z, fun h ↦ hz (h.elim (fun h1 ↦ Or.inl (by rw [← h1]; simp))
      (fun h2 ↦ Or.inr (by rw [← h2]; simp))), by simp⟩⟩

private lemma galeEvenness_add_two_iff {d : ℕ} {j₁ j₂ : Fin (d + 2)} (hne : j₁ ≠ j₂) :
    GaleEvenness d (d + 2) (Finset.univ \ {j₁, j₂}) ↔ j₁.1 % 2 ≠ j₂.1 % 2 := by
  have hlt {a b : Fin (d + 2)} (hab : a < b) :
      GaleEvenness d (d + 2) (Finset.univ \ {a, b}) ↔ a.1 % 2 ≠ b.1 % 2 := by
    let I : Finset (Fin (d + 2)) := Finset.univ \ {a, b}
    have hIc : I.card = d := by rw [card_univ_sdiff, Finset.card_pair hab.ne]; omega
    obtain ⟨hIa, hIb⟩ := card_sdiff_pair_filter_gt hab
    have hG : GaleEvenness d (d + 2) I ↔
        (Even (I.filter (a < ·)).card ↔ Even (I.filter (b < ·)).card) := by
      refine ⟨fun h ↦ (galeEvenness_iff.mp h).2 a (by simp [I]) b (by simp [I]),
        fun he ↦ galeEvenness_iff.mpr ⟨hIc, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩⟩
      simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_not] at hy₁ hy₂
      rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;> simp [he]
    rw [hG, hIa, hIb]; simp only [Nat.even_iff]; have := Fin.lt_def.mp hab; have := b.2; omega
  rcases lt_or_gt_of_ne hne with h | h; · exact hlt h
  · rw [Finset.pair_comm, hlt h, ne_comm]

private lemma mem_cyclicPolytopeAut_add_two_iff {d : ℕ} {σ : Equiv.Perm (Fin (d + 2))} :
    σ ∈ cyclicPolytopeAut d (d + 2) ↔
      ∀ a b : Fin (d + 2), a.1 % 2 = b.1 % 2 → (σ a).1 % 2 = (σ b).1 % 2 := by
  rw [mem_cyclicPolytopeAut_iff]
  refine ⟨fun hσ a b hab ↦ ?_, fun h I hI ↦ ?_⟩
  · rcases eq_or_ne a b with rfl | hne; · rfl
    have hnot := mt ((galeEvenness_image_iff (mem_cyclicPolytopeAut_iff.mpr hσ)
      (Finset.univ \ {a, b})).mp)
      (by rw [galeEvenness_add_two_iff hne]; exact not_not.mpr hab)
    rwa [image_univ_sdiff_pair, galeEvenness_add_two_iff (σ.injective.ne hne), not_not] at hnot
  · have hiff (a b : Fin (d + 2)) : a.1 % 2 = b.1 % 2 ↔ (σ a).1 % 2 = (σ b).1 % 2 := by
      refine ⟨h a b, fun hs ↦ by_contra fun hne ↦ ?_⟩
      let z : Fin (d + 2) := if (σ a).1 % 2 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hm := Nat.mod_two_eq_zero_or_one (σ⁻¹ z).1
      have hma := Nat.mod_two_eq_zero_or_one a.1; have hmb := Nat.mod_two_eq_zero_or_one b.1
      have hz : (σ (σ⁻¹ z)).1 % 2 = (σ a).1 % 2 :=
        ((show (σ⁻¹ z).1 % 2 = a.1 % 2 ∨ (σ⁻¹ z).1 % 2 = b.1 % 2 by omega).elim
          (fun ha ↦ h _ a ha) (fun hb ↦ (h _ b hb).trans hs.symm))
      rw [show σ (σ⁻¹ z) = z by simp] at hz; dsimp [z] at hz; split_ifs at hz <;> simp_all
    obtain ⟨a, b, hab, hdiff⟩ := Finset.card_eq_two.mp
      (by rw [card_univ_sdiff, (galeEvenness_iff.mp hI).1]; omega)
    have hIeq : I = Finset.univ \ {a, b} := by
      ext k; have hk := congrArg (k ∈ ·) hdiff
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hk ⊢; rw [← hk]; exact not_not.symm
    rw [hIeq, image_univ_sdiff_pair, galeEvenness_add_two_iff (σ.injective.ne hab)]
    exact fun heq ↦ (galeEvenness_add_two_iff hab).mp (hIeq ▸ hI) ((hiff a b).mpr heq)

private def evenSplitEquiv {d : ℕ} (hd : Even d) : Fin (d + 2) ≃ Fin 2 × Fin ((d + 2) / 2) where
  toFun i := (⟨i.1 % 2, Nat.mod_lt _ two_pos⟩, ⟨i.1 / 2, by obtain ⟨k, rfl⟩ := hd; omega⟩)
  invFun p := ⟨p.2.1 * 2 + p.1.1, by obtain ⟨k, rfl⟩ := hd; omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private noncomputable def cyclicPolytopeAutEvenSuccMap {d : ℕ} (hd : Even d) :
    TauCeti.WreathProduct (Equiv.Perm (Fin ((d + 2) / 2))) (Fin 2) →*
      cyclicPolytopeAut d (d + 2) := by
  let m := (d + 2) / 2; have hm : 2 * m = d + 2 := by obtain ⟨k, rfl⟩ := hd; omega
  have hmpos : 0 < m := by omega
  let e := evenSplitEquiv hd
  let f := TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin m)) (Fin 2) (Fin m)
  have hmem (σ : Equiv.Perm (Fin (d + 2))) :
      σ ∈ cyclicPolytopeAut d (d + 2) ↔ e.permCongr σ ∈ f.range := by
    rw [mem_cyclicPolytopeAut_add_two_iff, TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
    refine ⟨fun h ↦ ?_, fun ⟨τ, hτ⟩ a b hab ↦ ?_⟩
    · let g : Fin 2 → Fin 2 := fun p ↦ (e (σ (e.symm (p, ⟨0, hmpos⟩)))).1
      have hg (x : Fin 2 × Fin m) : (e.permCongr σ x).1 = g x.1 := Fin.ext (by
        simpa [Equiv.permCongr_apply, e, evenSplitEquiv, g] using
          h ⟨x.2.1 * 2 + x.1.1, by omega⟩ ⟨x.1.1, by omega⟩ (by simp))
      have hinj : Function.Injective g := fun p₁ p₂ hp ↦ by_contra fun hne ↦ by
        have hp01 : g ⟨1, by omega⟩ = g ⟨0, by omega⟩ := by
          fin_cases p₁ <;> fin_cases p₂ <;> simp_all
        have hc (p : Fin 2) : g p = g 0 := match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => hp01
        obtain ⟨r, hr⟩ := (e.permCongr σ).surjective (⟨1 - (g 0).1, by omega⟩, ⟨0, hmpos⟩)
        have h1 := congrArg (Fin.val ∘ Prod.fst) hr; rw [Function.comp_apply, hg r, hc r.1] at h1
        dsimp at h1; omega
      exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩), hg⟩
    · have hea : (e a).1 = (e b).1 := Fin.ext (by simpa [e, evenSplitEquiv] using hab)
      have h1 : (e (σ a)).1 = (e (σ b)).1 := by
        simpa [Equiv.permCongr_apply] using
          (hτ (e a)).trans ((congrArg τ hea).trans (hτ (e b)).symm)
      simpa [e, evenSplitEquiv] using congrArg Fin.val h1
  exact
    { toFun := fun w ↦
        ⟨e.symm.permCongr (f w), (hmem _).mpr ⟨w, by ext x <;> simp [Equiv.permCongr_apply]⟩⟩
      map_one' := Subtype.ext (by ext x; simp [Equiv.permCongr_apply])
      map_mul' := fun w₁ w₂ ↦ Subtype.ext (by simp [map_mul, Equiv.permCongr_mul]) }

/-- For even `d` and `n = d + 2`, `cyclicPolytopeAut d (d + 2) ≃* S_{(d+2)/2} ≀ S_2`. -/
noncomputable def cyclicPolytopeAutEvenSuccEquiv {d : ℕ} (hd : Even d) :
    cyclicPolytopeAut d (d + 2) ≃*
      TauCeti.WreathProduct (Equiv.Perm (Fin ((d + 2) / 2))) (Fin 2) := by
  let m := (d + 2) / 2; have hm : 2 * m = d + 2 := by obtain ⟨k, rfl⟩ := hd; omega
  have hmpos : 0 < m := by omega
  let e := evenSplitEquiv hd
  let f := TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin m)) (Fin 2) (Fin m)
  have hsurj : Function.Surjective (cyclicPolytopeAutEvenSuccMap hd) := fun σ ↦ by
    have hmem := mem_cyclicPolytopeAut_add_two_iff.mp σ.2
    have hrg : e.permCongr σ.1 ∈ f.range := by
      rw [TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
      let g : Fin 2 → Fin 2 := fun p ↦ (e (σ.1 (e.symm (p, ⟨0, hmpos⟩)))).1
      have hg (x : Fin 2 × Fin m) : (e.permCongr σ.1 x).1 = g x.1 := Fin.ext (by
        simpa [Equiv.permCongr_apply, e, evenSplitEquiv, g] using
          hmem ⟨x.2.1 * 2 + x.1.1, by omega⟩ ⟨x.1.1, by omega⟩ (by simp))
      have hinj : Function.Injective g := fun p₁ p₂ hp ↦ by_contra fun hne ↦ by
        have hp01 : g ⟨1, by omega⟩ = g ⟨0, by omega⟩ := by
          fin_cases p₁ <;> fin_cases p₂ <;> simp_all
        have hc (p : Fin 2) : g p = g 0 := match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => hp01
        obtain ⟨r, hr⟩ := (e.permCongr σ.1).surjective (⟨1 - (g 0).1, by omega⟩, ⟨0, hmpos⟩)
        have h1 := congrArg (Fin.val ∘ Prod.fst) hr; rw [Function.comp_apply, hg r, hc r.1] at h1
        dsimp at h1; omega
      exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩), hg⟩
    obtain ⟨w, hw⟩ := hrg
    exact ⟨w, Subtype.ext (by
      dsimp [cyclicPolytopeAutEvenSuccMap]; rw [hw]; ext i
      simp only [Equiv.permCongr_apply, e, Equiv.symm_apply_apply, Equiv.apply_symm_apply])⟩
  have hinj : Function.Injective (cyclicPolytopeAutEvenSuccMap hd) := fun _ _ hw ↦ by
    have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
    exact TauCeti.WreathProduct.imprimitiveToPerm_injective _ _ _
      (e.symm.permCongr.injective (congrArg (fun z : cyclicPolytopeAut d (d + 2) ↦ z.1) hw))
  exact (MulEquiv.ofBijective (cyclicPolytopeAutEvenSuccMap hd) ⟨hinj, hsurj⟩).symm

/-- Modulo-2 block action of `cyclicPolytopeAutEvenSuccEquiv`. -/
theorem cyclicPolytopeAutEvenSuccEquiv_fst_mod {d : ℕ} (hd : Even d)
    (σ : cyclicPolytopeAut d (d + 2)) (i : Fin (d + 2)) :
    (σ.1 i).1 % 2 =
      ((cyclicPolytopeAutEvenSuccEquiv hd σ).right ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩).1 := by
  let w := cyclicPolytopeAutEvenSuccEquiv hd σ
  have hσ : σ = cyclicPolytopeAutEvenSuccMap hd w :=
    ((cyclicPolytopeAutEvenSuccEquiv hd).symm_apply_apply σ).symm
  have h1 := congrArg (fun z : cyclicPolytopeAut d (d + 2) ↦ (evenSplitEquiv hd (z.1 i)).1.1) hσ
  dsimp only [cyclicPolytopeAutEvenSuccMap, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.permCongr_apply, Equiv.symm_symm] at h1
  rw [TauCeti.WreathProduct.imprimitiveToPerm_apply] at h1
  simp only [evenSplitEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h1
  exact h1

/-- Sign formula for `cyclicPolytopeAutEvenSuccEquiv` when the top permutation is trivial. -/
theorem sign_cyclicPolytopeAutEvenSuccEquiv_of_right_eq_one {d : ℕ} (hd : Even d)
    {σ : cyclicPolytopeAut d (d + 2)}
    (hr : (cyclicPolytopeAutEvenSuccEquiv hd σ).right = 1) :
    Equiv.Perm.sign σ.1 =
      Equiv.Perm.sign ((cyclicPolytopeAutEvenSuccEquiv hd σ).left 0) *
        Equiv.Perm.sign ((cyclicPolytopeAutEvenSuccEquiv hd σ).left 1) := by
  let m := (d + 2) / 2
  let w := cyclicPolytopeAutEvenSuccEquiv hd σ
  have hwr : w.right = 1 := hr
  have hσ : σ = cyclicPolytopeAutEvenSuccMap hd w :=
    ((cyclicPolytopeAutEvenSuccEquiv hd).symm_apply_apply σ).symm
  have hval : σ.1 = (evenSplitEquiv hd).symm.permCongr
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin m)) (Fin 2) (Fin m) w) :=
    congrArg (fun z : cyclicPolytopeAut d (d + 2) ↦ z.1) hσ
  let s : Fin 2 × Fin m ≃ Fin m ⊕ Fin m :=
    { toFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := Sum.elim (fun q ↦ (0, q)) (fun q ↦ (1, q))
      left_inv := fun ⟨p, q⟩ ↦ by fin_cases p <;> rfl
      right_inv := by rintro (q | q) <;> rfl }
  have hconj : s.permCongr
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin m)) (Fin 2) (Fin m) w) =
      Equiv.Perm.sumCongr (w.left 0) (w.left 1) := by
    refine Equiv.Perm.ext ?_
    rintro (q | q) <;>
      simp [s, Equiv.permCongr_apply, TauCeti.WreathProduct.imprimitiveToPerm_apply, hwr]
  have hs1 := Equiv.Perm.sign_permCongr (evenSplitEquiv hd).symm
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin m)) (Fin 2) (Fin m) w)
  have hs2 := Equiv.Perm.sign_permCongr s
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin m)) (Fin 2) (Fin m) w)
  rw [hval, hs1, ← hs2, hconj, Equiv.Perm.sign_sumCongr]

/-- Image of `Fin.revPerm` under `cyclicPolytopeAutEvenSuccEquiv`. -/
theorem cyclicPolytopeAutEvenSuccEquiv_revPerm {d : ℕ} (hd : Even d) :
    let w := cyclicPolytopeAutEvenSuccEquiv hd
      ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d (d + 2)⟩
    w.right = Equiv.swap 0 1 ∧ w.left 0 = Fin.revPerm ∧ w.left 1 = Fin.revPerm := by
  let m := (d + 2) / 2; have hm : 2 * m = d + 2 := by obtain ⟨k, rfl⟩ := hd; omega
  let w₀ : TauCeti.WreathProduct (Equiv.Perm (Fin m)) (Fin 2) :=
    ⟨fun _ ↦ Fin.revPerm, Equiv.swap 0 1⟩
  have hw₀ : cyclicPolytopeAutEvenSuccMap hd w₀ =
      ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d (d + 2)⟩ := by
    refine Subtype.ext (Equiv.Perm.ext fun i ↦ Fin.ext ?_)
    dsimp only [cyclicPolytopeAutEvenSuccMap, MonoidHom.coe_mk, OneHom.coe_mk,
      Equiv.permCongr_apply, Equiv.symm_symm]
    rw [TauCeti.WreathProduct.imprimitiveToPerm_apply]
    simp only [evenSplitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, w₀]
    rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
    · have hp : (⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := Fin.ext h0
      rw [hp, Equiv.swap_apply_left]; dsimp
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    · have hp : (⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 := Fin.ext h1
      rw [hp, Equiv.swap_apply_right]; dsimp
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have heq : cyclicPolytopeAutEvenSuccEquiv hd
      ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d (d + 2)⟩ = w₀ := by
    rw [← hw₀]; exact (cyclicPolytopeAutEvenSuccEquiv hd).apply_symm_apply w₀
  rw [heq]; exact ⟨rfl, rfl, rfl⟩

/-- Parity preservation characterizes `cyclicPolytopeAut d (d + 2)` when `d` is odd. -/
theorem mem_cyclicPolytopeAut_odd_succ_iff {d : ℕ} (hd : Odd d)
    {σ : Equiv.Perm (Fin (d + 2))} :
    σ ∈ cyclicPolytopeAut d (d + 2) ↔ ∀ i : Fin (d + 2), (σ i).1 % 2 = i.1 % 2 := by
  let m₁ := (d + 3) / 2; let m₀ := (d + 2) / 2
  have hm : m₁ = m₀ + 1 := by obtain ⟨k, rfl⟩ := hd; omega
  have hd2 : 2 * m₀ + 1 = d + 2 := by obtain ⟨k, rfl⟩ := hd; omega
  rw [mem_cyclicPolytopeAut_add_two_iff]
  refine ⟨fun h ↦ ?_, fun h a b hab ↦ by rw [h a, h b, hab]⟩
  have heven (i : Fin (d + 2)) (hi : i.1 % 2 = 0) : (σ i).1 % 2 = 0 := by_contra fun ho ↦ by
    have hmod (k : Fin m₁) : (σ ⟨2 * k.1, by omega⟩).1 % 2 = 1 := by
      have := h ⟨2 * k.1, by omega⟩ i (by simp [hi]); omega
    let f : Fin m₁ → Fin m₀ := fun k ↦
      ⟨(σ ⟨2 * k.1, by omega⟩).1 / 2, by have := hmod k; have := (σ ⟨2 * k.1, by omega⟩).2; omega⟩
    have hinj : Function.Injective f := fun a b hab ↦ Fin.ext <| by
      have hma := hmod a; have hmb := hmod b; have heq := congrArg Fin.val hab; dsimp [f] at heq
      have h2 := congrArg Fin.val (σ.injective (Fin.ext (by omega :
        (σ ⟨2 * a.1, by omega⟩).1 = (σ ⟨2 * b.1, by omega⟩).1))); simp at h2; omega
    have := Fintype.card_le_of_injective f hinj; simp [Fintype.card_fin] at this; omega
  let E := Finset.univ.filter fun j : Fin (d + 2) ↦ j.1 % 2 = 0
  have hE : E.image σ = E := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ let ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy ▸ heven x (Finset.mem_filter.mp hx).2⟩)
    (by rw [Finset.card_image_of_injective _ σ.injective])
  intro i; rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1; · rw [heven i h0, h0]
  · by_contra hne
    have hmσ : σ i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := Nat.mod_two_eq_zero_or_one (σ i).1; omega⟩
    rw [← hE] at hmσ; obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmσ
    have hij : i = j := σ.injective hji.symm; have := (Finset.mem_filter.mp hj).2; omega

/-- For odd `d` and `n = d + 2`, `cyclicPolytopeAut d (d + 2) ≃* S_{(d+3)/2} × S_{(d+2)/2}`. -/
def cyclicPolytopeAutOddSuccEquiv {d : ℕ} (hd : Odd d) :
    cyclicPolytopeAut d (d + 2) ≃*
      Equiv.Perm (Fin ((d + 3) / 2)) × Equiv.Perm (Fin ((d + 2) / 2)) := by
  let m₁ := (d + 3) / 2; let m₀ := (d + 2) / 2
  have hm : m₁ = m₀ + 1 := by obtain ⟨k, rfl⟩ := hd; omega
  have hd2 : 2 * m₀ + 1 = d + 2 := by obtain ⟨k, rfl⟩ := hd; omega
  have hmem (σ : Equiv.Perm (Fin (d + 2))) := mem_cyclicPolytopeAut_odd_succ_iff hd (σ := σ)
  let e : Fin (d + 2) ≃ Fin m₁ ⊕ Fin m₀ :=
    { toFun := fun i ↦ if _ : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
        else Sum.inr ⟨i.1 / 2, by omega⟩
      invFun := Sum.elim (fun a ↦ ⟨2 * a.1, by omega⟩) (fun b ↦ ⟨2 * b.1 + 1, by omega⟩)
      left_inv := fun i ↦ Fin.ext (by dsimp; split_ifs <;> dsimp <;> omega)
      right_inv := by rintro (a | b) <;> simp [Fin.ext_iff]; omega }
  let e₀ : Fin m₁ ≃ {i : Fin (d + 2) // i.1 % 2 = 0} :=
    { toFun := fun a ↦ ⟨⟨2 * a.1, by omega⟩, by simp⟩, invFun := fun i ↦ ⟨i.1.1 / 2, by omega⟩,
      left_inv := fun a ↦ Fin.ext (by dsimp; omega),
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; dsimp; omega)) }
  let e₁ : Fin m₀ ≃ {i : Fin (d + 2) // i.1 % 2 = 1} :=
    { toFun := fun b ↦ ⟨⟨2 * b.1 + 1, by omega⟩, by simp⟩, invFun := fun i ↦ ⟨i.1.1 / 2, by omega⟩,
      left_inv := fun b ↦ Fin.ext (by dsimp; omega),
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; dsimp; omega)) }
  refine
    { toFun := fun σ ↦ (e₀.symm.permCongr (σ.1.subtypePerm fun i ↦ by rw [(hmem σ.1).mp σ.2]),
        e₁.symm.permCongr (σ.1.subtypePerm fun i ↦ by rw [(hmem σ.1).mp σ.2]))
      invFun := fun ⟨α, β⟩ ↦ ⟨e.symm.permCongr (Equiv.Perm.sumCongr α β), (hmem _).mpr fun i ↦ by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; split_ifs <;> simp <;> omega⟩
      left_inv := fun σ ↦ Subtype.ext (Equiv.Perm.ext fun i ↦ Fin.ext (by
        have hmod := (hmem σ.1).mp σ.2 i
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        dsimp only [e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; split_ifs with h0
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.permCongr_apply, Equiv.symm_symm,
            Equiv.Perm.subtypePerm_apply, Sum.elim_inl, e₀, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            Fin.val_mk]
          rw [show (⟨2 * (i.1 / 2), by omega⟩ : Fin (d + 2)) = i from Fin.ext (by dsimp; omega)]
          omega
        · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.permCongr_apply, Equiv.symm_symm,
            Equiv.Perm.subtypePerm_apply, Sum.elim_inr, e₁, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            Fin.val_mk]
          rw [show (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (d + 2)) = i from Fin.ext (by dsimp; omega)]
          omega))
      right_inv := fun ⟨α, β⟩ ↦ Prod.ext
        (Equiv.Perm.ext fun a ↦ Fin.ext (by
          simp [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, e, e₀]))
        (Equiv.Perm.ext fun b ↦ Fin.ext (by
          have hb : (⟨(2 * b.1 + 1) / 2, by omega⟩ : Fin m₀) = b := Fin.ext (by dsimp; omega)
          simp [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, e, e₁, hb]; omega))
      map_mul' := fun σ τ ↦ Prod.ext
        (Equiv.Perm.ext fun a ↦ by simp [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply])
        (Equiv.Perm.ext fun b ↦ by simp [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply]) }

/-- Sign compatibility of `cyclicPolytopeAutOddSuccEquiv`. -/
theorem sign_cyclicPolytopeAutOddSuccEquiv {d : ℕ} (hd : Odd d)
    (σ : cyclicPolytopeAut d (d + 2)) :
    Equiv.Perm.sign σ.1 =
      Equiv.Perm.sign (cyclicPolytopeAutOddSuccEquiv hd σ).1 *
        Equiv.Perm.sign (cyclicPolytopeAutOddSuccEquiv hd σ).2 := by
  let m₁ := (d + 3) / 2; let m₀ := (d + 2) / 2
  have hm : m₁ = m₀ + 1 := by obtain ⟨k, rfl⟩ := hd; omega
  have hd2 : 2 * m₀ + 1 = d + 2 := by obtain ⟨k, rfl⟩ := hd; omega
  let e : Fin (d + 2) ≃ Fin m₁ ⊕ Fin m₀ :=
    { toFun := fun i ↦ if _ : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
        else Sum.inr ⟨i.1 / 2, by omega⟩
      invFun := Sum.elim (fun a ↦ ⟨2 * a.1, by omega⟩) (fun b ↦ ⟨2 * b.1 + 1, by omega⟩)
      left_inv := fun i ↦ Fin.ext (by dsimp; split_ifs <;> dsimp <;> omega)
      right_inv := by rintro (a | b) <;> simp [Fin.ext_iff]; omega }
  have hval : σ.1 = e.symm.permCongr (Equiv.Perm.sumCongr
      (cyclicPolytopeAutOddSuccEquiv hd σ).1 (cyclicPolytopeAutOddSuccEquiv hd σ).2) := by
    have hback := congrArg (fun z : cyclicPolytopeAut d (d + 2) ↦ z.1)
      ((cyclicPolytopeAutOddSuccEquiv hd).symm_apply_apply σ).symm
    rw [hback]; rfl
  rw [hval, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private abbrev PathGaleEven (k n : ℕ) (K : Finset (Fin n)) : Prop :=
  K.card = 2 * k ∧ ∀ j ∉ K, (K.filter (j < ·)).card % 2 = 0

private lemma pathGaleEven_to_gale {m N : ℕ} {K : Finset (Fin N)} (h : PathGaleEven m N K) :
    GaleEvenness (2 * m) N K :=
  galeEvenness_iff.mpr
    ⟨h.1, fun _ h1 _ h2 ↦ iff_of_true (Nat.even_iff.mpr (h.2 _ h1)) (Nat.even_iff.mpr (h.2 _ h2))⟩

private lemma card_pathGaleEven_filter_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n)
    {u : Fin n} (hu1 : 1 ≤ u.1) (hu2 : u.1 ≤ n - 2) :
    (Finset.univ.filter fun K : Finset (Fin n) ↦ PathGaleEven k n K ∧ u ∉ K).card <
      (Finset.univ.filter fun K : Finset (Fin n) ↦
        PathGaleEven k n K ∧ (⟨0, by omega⟩ : Fin n) ∉ K).card := by
  let z : Fin n := ⟨0, by omega⟩
  let φ : Fin n → Fin n := fun i ↦ if _ : i.1 < u.1 then ⟨i.1 + 1, by omega⟩ else i
  have hφ_inj : Set.InjOn φ {i : Fin n | i ≠ u} := fun _ _ _ _ heq ↦ by
    dsimp [φ] at heq; split_ifs at heq <;> simp_all [Fin.ext_iff] <;> omega
  let L := Finset.univ.filter fun K : Finset (Fin n) ↦ PathGaleEven k n K ∧ u ∉ K
  let R := Finset.univ.filter fun K : Finset (Fin n) ↦ PathGaleEven k n K ∧ z ∉ K
  have hmap : L.image (Finset.image φ) ⊆ R := fun K' hK' ↦ by
    obtain ⟨K, hKL, rfl⟩ := Finset.mem_image.mp hK'
    obtain ⟨⟨hKc, hKe⟩, huK⟩ := (Finset.mem_filter.mp hKL).2
    have hKsub : (K : Set (Fin n)) ⊆ {i | i ≠ u} := fun i hi h ↦ huK (h ▸ hi)
    have hge (x : Fin n) : 1 ≤ (φ x).1 := by
      dsimp [φ]; split_ifs <;> [exact Nat.succ_pos _; omega]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, fun j hj ↦ ?_⟩, fun hz ↦ by
      obtain ⟨x, _, hxz⟩ := Finset.mem_image.mp hz; have := hge x
      rw [hxz] at this; simp [z] at this⟩
    · rw [Finset.card_image_of_injOn (hφ_inj.mono hKsub), hKc]
    · by_cases hj0 : j = z
      · rw [hj0, Finset.filter_true_of_mem fun _ hi ↦ by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
            exact Fin.lt_def.mpr (by have := hge x; simp [z]; omega),
          Finset.card_image_of_injOn (hφ_inj.mono hKsub), hKc]; omega
      · let j₀ : Fin n := if j.1 ≤ u.1 then ⟨j.1 - 1, by omega⟩ else j
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
        have hj₀_eq : ∀ x ∈ K, j < φ x ↔ j₀ < x := fun x hx ↦ by
          have hxu : x.1 ≠ u.1 := fun h ↦ huK (Fin.ext h ▸ hx)
          by_cases h1 : x.1 < u.1 <;> by_cases h2 : j.1 ≤ u.1 <;>
            simp only [φ, j₀, h1, h2, dite_true, dite_false, ite_true, ite_false,
              Fin.lt_def] <;> omega
        have hj₀_φ : φ j₀ = j := by
          by_cases h : j.1 ≤ u.1
          · have hlt : (⟨j.1 - 1, by omega⟩ : Fin n).1 < u.1 := by dsimp; omega
            simp only [φ, j₀, h, ite_true, hlt, dite_true]; exact Fin.ext (by dsimp; omega)
          · have hnlt : ¬ j.1 < u.1 := by omega
            simp only [φ, j₀, h, ite_false, hnlt, dite_false]
        have hj₀K : j₀ ∉ K := fun h ↦ hj (Finset.mem_image.mpr ⟨j₀, h, hj₀_φ⟩)
        have hf : (K.image φ).filter (j < ·) = (K.filter (j₀ < ·)).image φ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_image]
          exact ⟨by rintro ⟨⟨x, hx, rfl⟩, hxi⟩; exact ⟨x, ⟨hx, (hj₀_eq x hx).mp hxi⟩, rfl⟩,
            by rintro ⟨x, ⟨hx, hxj⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hj₀_eq x hx).mpr hxj⟩⟩
        rw [hf, Finset.card_image_of_injOn
          (hφ_inj.mono fun x hx ↦ hKsub (Finset.mem_filter.mp hx).1)]; exact hKe j₀ hj₀K
  have hinjL : Set.InjOn (Finset.image φ) (L : Set (Finset (Fin n))) := fun K₁ hK₁ K₂ hK₂ heq ↦ by
    have hu1' := (Finset.mem_filter.mp hK₁).2.2; have hu2' := (Finset.mem_filter.mp hK₂).2.2
    ext i; by_cases hiu : i = u; · subst hiu; simp [hu1', hu2']
    exact ⟨fun hi ↦ let ⟨j, hj, hji⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem φ hi)
        (hφ_inj (fun h ↦ hu2' (h ▸ hj)) hiu hji) ▸ hj,
      fun hi ↦ let ⟨j, hj, hji⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem φ hi)
        (hφ_inj (fun h ↦ hu1' (h ▸ hj)) hiu hji) ▸ hj⟩
  let p := min (k - 1) ((u.1 - 1) / 2); let q := (k - 1) - p
  have hq : u.1 + 2 + 2 * q ≤ n := by omega
  let K₀ := blk n 1 (1 + 2 * p) ∪ blk n u.1 (u.1 + 2 + 2 * q)
  have hdisj : Disjoint (blk n 1 (1 + 2 * p)) (blk n u.1 (u.1 + 2 + 2 * q)) :=
    disjoint_blk (by omega)
  have hK₀R : K₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by
    rw [Finset.card_union_of_disjoint hdisj, card_blk (by omega), card_blk hq]; omega, fun j hj ↦ by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ← Nat.even_iff]
    exact (even_filter_gt_blk (by rw [Nat.add_sub_cancel_left]; exact even_two_mul p) (by omega)
      fun h ↦ hj (Finset.mem_union_left _ h)).add (even_filter_gt_blk
      ((by omega : u.1 + 2 + 2 * q - u.1 = 2 * (1 + q)) ▸ even_two_mul (1 + q)) hq
      fun h ↦ hj (Finset.mem_union_right _ h))⟩, fun hz ↦ by
    rcases Finset.mem_union.mp hz with h | h <;>
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, z] at h <;> omega⟩
  have hnot : K₀ ∉ L.image (Finset.image φ) := fun hmem ↦ by
    obtain ⟨K, hKL, hKeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨⟨hKc, hKe⟩, huK⟩ := (Finset.mem_filter.mp hKL).2; let M := blk n 1 (u.1 + 1)
    have hodd : Odd (K₀ ∩ M).card := by
      have hK₀M : K₀ ∩ M = insert u (blk n 1 (1 + 2 * p)) := by
        ext i; simp only [K₀, M, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, blk,
          Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
      rw [hK₀M, Finset.card_insert_of_notMem (by simp [blk]; omega), card_blk (by omega)]
      exact ⟨p, by omega⟩
    have heven : Even ((K.image φ) ∩ M).card := by
      have hKM : (K.image φ) ∩ M = (K.filter (· < u)).image φ := by
        ext i; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨⟨x, hx, hxi⟩, hiM⟩ ↦ ?_, fun ⟨x, ⟨hx, hxu⟩, hxi⟩ ↦ ?_⟩
        · simp only [M, blk, Finset.mem_filter, Finset.mem_univ, true_and] at hiM
          refine ⟨x, ⟨hx, by_contra fun hge ↦ ?_⟩, hxi⟩
          dsimp [φ] at hxi; split_ifs at hxi with hxu
          · exact absurd (Fin.lt_def.mpr hxu) hge
          · have : x.1 ≠ u.1 := fun h ↦ huK (Fin.ext h ▸ hx); subst hxi; omega
        · refine ⟨⟨x, hx, hxi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hxx : φ x = ⟨x.1 + 1, by omega⟩ := by
            simp only [φ]; split_ifs with h'; · rfl
            · exact absurd (Fin.lt_def.mp hxu) h'
          rw [hxx] at hxi; have := congrArg Fin.val hxi; dsimp at this
          have := Fin.lt_def.mp hxu; omega
      rw [hKM, Finset.card_image_of_injOn (hφ_inj.mono fun x hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hx; exact fun h ↦ huK (h ▸ hx.1))]
      have hpc := card_filter_lt_add_gt K huK; have := hKe u huK; rw [hKc] at hpc
      rw [Nat.even_iff]; omega
    rw [← hKeq] at hodd; exact Nat.not_even_iff_odd.mpr hodd heven
  rw [← Finset.card_image_of_injOn hinjL]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hmap).mpr ⟨K₀, hK₀R, hnot⟩)

private lemma pathGaleEven_rev {m N : ℕ} {K : Finset (Fin N)} (hK : PathGaleEven m N K) :
    PathGaleEven m N (K.image Fin.revPerm) := by
  refine ⟨by rw [Finset.card_image_of_injective _ Fin.revPerm.injective, hK.1], fun j hj ↦ ?_⟩
  have hsum := card_filter_gt_rev K hj; have := hK.2 _ (notMem_image_rev hj); have := hK.1; omega

private lemma pathGaleEven_zero_or_last {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m + 2 ≤ N)
    {ψ : Equiv.Perm (Fin N)} (hψ : ∀ K, PathGaleEven m N K → PathGaleEven m N (K.image ψ)) :
    ψ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨ ψ ⟨0, by omega⟩ = ⟨N - 1, by omega⟩ := by
  by_contra hbad; push Not at hbad; let u := ψ ⟨0, by omega⟩
  have hu1 : 1 ≤ u.1 := Nat.pos_of_ne_zero fun h ↦ hbad.1 (Fin.ext h)
  have hu2 : u.1 ≤ N - 2 := by have : u.1 ≠ N - 1 := fun h ↦ hbad.2 (Fin.ext h); have := u.2; omega
  have hlt := card_pathGaleEven_filter_lt hm hN hu1 hu2
  have hsub : (Finset.univ.filter fun K : Finset (Fin N) ↦
        PathGaleEven m N K ∧ (⟨0, by omega⟩ : Fin N) ∉ K).image (Finset.image ψ) ⊆
      Finset.univ.filter fun K : Finset (Fin N) ↦ PathGaleEven m N K ∧ u ∉ K := fun K' hK' ↦ by
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'; obtain ⟨hP, h0K⟩ := (Finset.mem_filter.mp hK).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ K hP,
      fun h ↦ h0K (by obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h; exact ψ.injective hae ▸ ha)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Finset.image_injective ψ.injective)] at hle; omega

private lemma pathGaleEven_base_fix {m : ℕ} {ψ : Equiv.Perm (Fin (2 * m + 2))}
    (hψ : ∀ K, PathGaleEven m (2 * m + 2) K → PathGaleEven m (2 * m + 2) (K.image ψ))
    (h0 : ψ ⟨0, by omega⟩ = ⟨0, by omega⟩) : ψ = 1 := by
  have hpair {a b : Fin (2 * m + 2)} (hne : a ≠ b) :
      PathGaleEven m (2 * m + 2) (Finset.univ \ {a, b}) ↔
        ((a < b ∧ a.1 % 2 = 0 ∧ b.1 % 2 = 1) ∨ (b < a ∧ b.1 % 2 = 0 ∧ a.1 % 2 = 1)) := by
    have hlt {x y : Fin (2 * m + 2)} (hxy : x < y) :
        PathGaleEven m (2 * m + 2) (Finset.univ \ {x, y}) ↔ x.1 % 2 = 0 ∧ y.1 % 2 = 1 := by
      let K := (Finset.univ : Finset (Fin (2 * m + 2))) \ {x, y}
      have hKc : K.card = 2 * m := by rw [card_univ_sdiff, Finset.card_pair hxy.ne]; omega
      obtain ⟨hKx, hKy⟩ := card_sdiff_pair_filter_gt hxy
      refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨hKc, fun j hj ↦ ?_⟩⟩
      · have h1 := h.2 x (by simp); have h2 := h.2 y (by simp)
        rw [hKx] at h1; rw [hKy] at h2; have := Fin.lt_def.mp hxy; have := y.2; omega
      · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_not] at hj; rcases hj with rfl | rfl
        · rw [hKx]; have := Fin.lt_def.mp hxy; have := y.2; omega
        · rw [hKy]; have := j.2; omega
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hlt h]; exact ⟨fun ⟨ha, hb⟩ ↦ Or.inl ⟨h, ha, hb⟩, fun h' ↦
        h'.elim (fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩) fun ⟨hgt, _⟩ ↦ absurd h (lt_asymm hgt)⟩
    · rw [Finset.pair_comm, hlt h]; exact ⟨fun ⟨ha, hb⟩ ↦ Or.inr ⟨h, ha, hb⟩, fun h' ↦
        h'.elim (fun ⟨hgt, _⟩ ↦ absurd h (lt_asymm hgt)) fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩⟩
  have hψ_iff := perm_pres_iff ψ hψ
  have hodd_pres (y : Fin (2 * m + 2)) : (ψ y).1 % 2 = 1 ↔ y.1 % 2 = 1 := by
    by_cases hy0 : y = ⟨0, by omega⟩; · subst hy0; rw [h0]
    · have hy0' : ψ y ≠ ⟨0, by omega⟩ := fun h ↦ hy0 (ψ.injective (h.trans h0.symm))
      have h1 := hψ_iff (Finset.univ \ {⟨0, by omega⟩, y})
      rw [image_univ_sdiff_pair, h0, hpair hy0'.symm, hpair (Ne.symm hy0)] at h1
      simpa [Fin.pos_iff_ne_zero.mpr hy0', Fin.pos_iff_ne_zero.mpr hy0] using h1
  let S (z : Fin (2 * m + 2)) := Finset.univ.filter fun y : Fin (2 * m + 2) ↦
    y ≠ z ∧ PathGaleEven m (2 * m + 2) (Finset.univ \ {z, y})
  have hmemS (z y : Fin (2 * m + 2)) : y ∈ S z ↔
      (z < y ∧ z.1 % 2 = 0 ∧ y.1 % 2 = 1) ∨ (y < z ∧ y.1 % 2 = 0 ∧ z.1 % 2 = 1) := by
    rw [Finset.mem_filter]; refine ⟨fun ⟨_, hne, hP⟩ ↦ (hpair hne.symm).mp hP, fun h ↦ ?_⟩
    have hne : y ≠ z := h.elim (fun h' ↦ h'.1.ne') (fun h' ↦ h'.1.ne)
    exact ⟨Finset.mem_univ _, hne, (hpair hne.symm).mpr h⟩
  have hS_ne {a b : Fin (2 * m + 2)} (hab : a < b) (hmod : a.1 % 2 = b.1 % 2) :
      (S a).card ≠ (S b).card := by
    have hlt := Fin.lt_def.mp hab; have hb2 := b.2; let w : Fin (2 * m + 2) := ⟨a.1 + 1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one a.1 with ha0 | ha1
    · have hss : S b ⊂ S a := Finset.ssubset_iff_of_subset (fun y hy ↦ by
        rw [hmemS] at hy ⊢; rcases hy with ⟨hby, _, hy1⟩ | ⟨_, _, hb1⟩
        · exact Or.inl ⟨hab.trans hby, ha0, hy1⟩
        · omega) |>.mpr ⟨w, (hmemS a w).mpr (Or.inl ⟨Fin.lt_def.mpr (by dsimp [w]; omega),
        ha0, by dsimp [w]; omega⟩), fun hw ↦ by
        rw [hmemS] at hw; rcases hw with ⟨hbw, _, _⟩ | ⟨_, _, _⟩
        · have := Fin.lt_def.mp hbw; dsimp [w] at this; omega
        · omega⟩
      exact (Finset.card_lt_card hss).ne'
    · have hss : S a ⊂ S b := Finset.ssubset_iff_of_subset (fun y hy ↦ by
        rw [hmemS] at hy ⊢; rcases hy with ⟨_, ha0, _⟩ | ⟨hya, hy0, _⟩
        · omega
        · exact Or.inr ⟨hya.trans hab, hy0, by omega⟩) |>.mpr ⟨w, (hmemS b w).mpr (Or.inr
        ⟨Fin.lt_def.mpr (by dsimp [w]; omega), by dsimp [w]; omega, by omega⟩), fun hw ↦ by
        rw [hmemS] at hw; rcases hw with ⟨_, _, _⟩ | ⟨hwa, _, _⟩
        · omega
        · have := Fin.lt_def.mp hwa; dsimp [w] at this; omega⟩
      exact (Finset.card_lt_card hss).ne
  refine Equiv.Perm.ext fun z ↦ ?_
  have hbij : (S z).image ψ = S (ψ z) := by
    ext y; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, ⟨hwz, hP⟩, hwy⟩ ↦ ⟨hwy ▸ ψ.injective.ne hwz,
        by rwa [← hwy, ← image_univ_sdiff_pair, hψ_iff]⟩,
      fun ⟨hyz, hP⟩ ↦ ⟨ψ⁻¹ y, ⟨fun h ↦ hyz ((Equiv.symm_apply_eq ψ).mp h),
        (hψ_iff _).mp (by simpa [image_univ_sdiff_pair] using hP)⟩, by simp⟩⟩
  have hcard := congrArg Finset.card hbij
  rw [Finset.card_image_of_injective _ ψ.injective] at hcard
  have hmod : (ψ z).1 % 2 = z.1 % 2 := by
    have := hodd_pres z; have := Nat.mod_two_eq_zero_or_one z.1
    have := Nat.mod_two_eq_zero_or_one (ψ z).1; omega
  rcases lt_trichotomy (ψ z) z with hlt | heq | hgt
  · exact absurd hcard.symm (hS_ne hlt hmod)
  · exact heq
  · exact absurd hcard (hS_ne hgt hmod.symm)

private lemma pathGaleEven_restrict_succ {m M : ℕ} {ρ : Equiv.Perm (Fin (M + 1))} (h0 : ρ 0 = 0)
    (hρ : ∀ K, PathGaleEven m (M + 1) K → GaleEvenness (2 * m) (M + 1) (K.image ρ)) :
    ∃ ψ : Equiv.Perm (Fin M), (∀ i : Fin M, (ψ i).succ = ρ i.succ) ∧
      (∀ K, PathGaleEven m M K → PathGaleEven m M (K.image ψ)) := by
  let e : Fin M ≃ {i : Fin (M + 1) // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, invFun := fun i ↦ i.1.pred i.2,
      left_inv := fun i ↦ Fin.pred_succ i,
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  let ψ := e.symm.permCongr (ρ.subtypePerm fun i ↦ by nth_rw 1 [← h0]; exact ρ.injective.ne_iff)
  have hψ_app (i : Fin M) : (ψ i).succ = ρ i.succ := by
    simp [ψ, Equiv.permCongr_apply, e, Equiv.Perm.subtypePerm_apply]
  refine ⟨ψ, hψ_app, fun K hK ↦ ?_⟩
  have hKS : PathGaleEven m (M + 1) (K.image Fin.succ) := by
    refine ⟨by rw [Finset.card_image_of_injective _ (Fin.succ_injective M), hK.1], fun j hj ↦ ?_⟩
    by_cases hj0 : j = 0
    · rw [hj0, Finset.filter_true_of_mem fun i hi ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; exact Fin.succ_pos a,
        Finset.card_image_of_injective _ (Fin.succ_injective M), hK.1]; omega
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      rw [card_filter_gt_image_of_strictMono Fin.strictMono_succ]
      exact hK.2 j' fun h ↦ hj (Finset.mem_image_of_mem _ h)
  have hG := hρ _ hKS
  have himg : (K.image Fin.succ).image ρ = (K.image ψ).image Fin.succ := by
    ext i; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨ψ b, ⟨b, hb, rfl⟩, hψ_app b⟩,
      by rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b.succ, ⟨b, hb, rfl⟩, (hψ_app b).symm⟩⟩
  rw [himg] at hG
  have h0n : (0 : Fin (M + 1)) ∉ (K.image ψ).image Fin.succ := fun h ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h; exact Fin.succ_ne_zero a ha
  have hG' := galeEvenness_iff.mp hG
  refine ⟨by rw [← Finset.card_image_of_injective _ (Fin.succ_injective M), hG'.1], fun j hj ↦ ?_⟩
  have hjn : j.succ ∉ (K.image ψ).image Fin.succ := fun h ↦ by
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h; exact hj (Fin.succ_injective M hae ▸ ha)
  have hiff := hG'.2 j.succ hjn 0 h0n
  have h0f : ((K.image ψ).image Fin.succ).filter ((0 : Fin (M + 1)) < ·) =
      (K.image ψ).image Fin.succ := Finset.filter_true_of_mem fun _ hi ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; exact Fin.succ_pos a
  rw [card_filter_gt_image_of_strictMono Fin.strictMono_succ, h0f, hG'.1] at hiff
  exact Nat.even_iff.mp (hiff.mpr (even_two_mul m))

private lemma perm_pathGaleEven_eq_one_or_rev {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m + 2 ≤ N)
    (ψ : Equiv.Perm (Fin N)) (hψ : ∀ K, PathGaleEven m N K → PathGaleEven m N (K.image ψ)) :
    ψ = 1 ∨ ψ = Fin.revPerm := by
  have hconj {M : ℕ} {φ : Equiv.Perm (Fin M)}
      (hφ : ∀ K, PathGaleEven m M K → PathGaleEven m M (K.image φ)) :
      ∀ K, PathGaleEven m M K →
        PathGaleEven m M (K.image ⇑((Fin.revPerm : Equiv.Perm (Fin M)) * φ)) := fun K hK ↦ by
    rw [show K.image ⇑((Fin.revPerm : Equiv.Perm (Fin M)) * φ) = (K.image φ).image Fin.revPerm by
      ext i; simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨φ a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩]
    exact pathGaleEven_rev (hφ K hK)
  have hind : ∀ (k N : ℕ), 2 * m + 2 ≤ N → N - (2 * m + 2) = k →
      ∀ (φ : Equiv.Perm (Fin N)), (∀ K, PathGaleEven m N K → PathGaleEven m N (K.image φ)) →
      φ = 1 ∨ φ = Fin.revPerm := fun k ↦ by
    induction k with
    | zero =>
      intro N hN hk φ hφ; obtain rfl : N = 2 * m + 2 := by omega
      rcases pathGaleEven_zero_or_last hm hN hφ with h0 | hlast
      · exact Or.inl (pathGaleEven_base_fix hφ h0)
      · right; have hfp := pathGaleEven_base_fix (ψ := Fin.revPerm * φ) (hconj hφ) (Fin.ext <| by
          rw [Equiv.Perm.mul_apply, hlast, Fin.revPerm_apply, Fin.val_rev]; dsimp; omega)
        exact Equiv.Perm.ext fun i ↦ by
          simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm _ ↦ Fin.revPerm (p i)) hfp
    | succ k ih =>
      intro N hN hk φ hφ; obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have ihM := ih M (by omega) (by omega)
      have hfix_step (ρ : Equiv.Perm (Fin (M + 1)))
          (hρ : ∀ K, PathGaleEven m (M + 1) K → PathGaleEven m (M + 1) (K.image ρ))
          (h0 : ρ 0 = 0) : ρ = 1 := by
        obtain ⟨ψ', hψ'_app, hψ'⟩ := pathGaleEven_restrict_succ h0 fun K hK ↦
          pathGaleEven_to_gale (hρ K hK)
        rcases ihM ψ' hψ' with h1 | hrev
        · exact Equiv.Perm.ext fun i ↦ Fin.cases h0 (fun j ↦ by
            have := congrArg (fun f : Equiv.Perm (Fin M) ↦ f j) h1; rw [← hψ'_app j, this]; rfl) i
        · exfalso; obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
          let K := blk (M' + 2) 0 (2 * m)
          have hKP : PathGaleEven m (M' + 2) K := ⟨card_blk (by omega), fun j hj ↦ by
            have hjg : 2 * m ≤ j.1 := by
              simp only [K, blk, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                not_lt] at hj; exact hj (Nat.zero_le _)
            rw [Finset.filter_eq_empty_iff.mpr fun i hi h ↦ by
              simp only [K, blk, Finset.mem_filter] at hi
              exact not_le_of_gt (Fin.lt_def.mp h) (by omega), Finset.card_empty]⟩
          have hKP' := hρ K hKP
          have h1n : (1 : Fin (M' + 2)) ∉ K.image ρ := fun h ↦ by
            obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp h
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · rw [h0] at hie; exact absurd (congrArg Fin.val hie) (by simp)
            · rw [← hψ'_app j, hrev] at hie
              have := congrArg Fin.val hie; simp [K, blk, Fin.val_rev] at hi this; omega
          have hflt : (K.image ρ).filter ((1 : Fin (M' + 2)) < ·) = (K.image ρ).erase 0 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase]
            refine ⟨fun ⟨hi, hlt⟩ ↦ ⟨fun h ↦ by subst h; simp at hlt, hi⟩, fun ⟨hi0, hi⟩ ↦ ⟨hi, by
              have hi1 : i ≠ 1 := fun h ↦ h1n (h ▸ hi)
              have h1v : (1 : Fin (M' + 2)).1 = 1 := Nat.mod_eq_of_lt (by omega : 1 < M' + 2)
              have h0v : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext (by rw [h]; rfl))
              have h1v' : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext (h.trans h1v.symm))
              exact Fin.lt_def.mpr (by rw [h1v]; omega)⟩⟩
          have h0in : (0 : Fin (M' + 2)) ∈ K.image ρ :=
            Finset.mem_image.mpr ⟨0, by simp [K, blk]; omega, h0⟩
          have hodd : ((K.image ρ).filter ((1 : Fin (M' + 2)) < ·)).card % 2 = 1 := by
            rw [hflt, Finset.card_erase_of_mem h0in, hKP'.1]; omega
          have h1e := hKP'.2 _ h1n; rw [hodd] at h1e; simp at h1e
      rcases pathGaleEven_zero_or_last hm (by omega : 2 * m + 2 ≤ M + 1) hφ with h0 | hlast
      · exact Or.inl (hfix_step φ hφ h0)
      · right; have hfp := hfix_step (Fin.revPerm * φ) (hconj hφ) (Fin.ext <| by
          rw [Equiv.Perm.mul_apply, show (0 : Fin (M + 1)) = ⟨0, by omega⟩ from rfl, hlast,
            Fin.revPerm_apply, Fin.val_rev]; dsimp; omega)
        exact Equiv.Perm.ext fun i ↦ by
          simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm _ ↦ Fin.revPerm (p i)) hfp
  exact hind (N - (2 * m + 2)) N hN rfl ψ hψ

private def rotPerm (M : ℕ) : Equiv.Perm (Fin (M + 1)) where
  toFun i := if _ : i.1 < M then ⟨i.1 + 1, by omega⟩ else 0
  invFun i := if _ : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨M, Nat.lt_succ_self M⟩
  left_inv i := Fin.ext (by have := i.2; by_cases h : i.1 < M <;> simp [h]; omega)
  right_inv i := Fin.ext (by
    have := i.2; by_cases h : 0 < i.1; · simp [h, show i.1 - 1 < M by omega]; omega
    · simp [h]; omega)

private lemma rotPerm_mem_cyclicPolytopeAut {d M : ℕ} (hd : Even d) :
    rotPerm M ∈ cyclicPolytopeAut d (M + 1) := by
  rw [mem_cyclicPolytopeAut_iff]; intro I hI
  let zn : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩; let r := rotPerm M
  have hr_app (i : Fin (M + 1)) : r i = if _ : i.1 < M then ⟨i.1 + 1, by omega⟩ else 0 := rfl
  have hr_inv (i : Fin (M + 1)) : r⁻¹ i = if 0 < i.1 then ⟨i.1 - 1, by omega⟩ else zn := rfl
  have hznm : ¬ zn.1 < M := by simp [zn]
  have hflt_pos {j : Fin (M + 1)} (hj : j ∉ I.image r) (hj0 : 0 < j.1) :
      (I.image r).filter (j < ·) = ((I.filter (r⁻¹ j < ·)).erase zn).image r := by
    ext i; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨k, hk, rfl⟩, hjk⟩
      have hkn : k.1 < M := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) fun h ↦ by
        have hkz : k = zn := Fin.ext h
        rw [hkz, hr_app, dite_eq_right hznm] at hjk
        exact not_le_of_gt (Fin.lt_def.mp hjk) (Nat.zero_le j.1)
      refine ⟨k, ⟨fun h ↦ hkn.ne (congrArg Fin.val h), hk, ?_⟩, rfl⟩
      simp only [hr_app, hkn, dite_true, Fin.lt_def] at hjk
      simp only [hr_inv, hj0, ite_true, Fin.lt_def]; omega
    · rintro ⟨k, ⟨hkzn, hk, hkj⟩, rfl⟩
      have hkn : k.1 < M := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
        fun h ↦ hkzn (Fin.ext (by simp [zn, h]))
      refine ⟨⟨k, hk, rfl⟩, ?_⟩
      simp only [hr_inv, hj0, ite_true, Fin.lt_def] at hkj
      simp only [hr_app, hkn, dite_true, Fin.lt_def]; omega
  have hI' := galeEvenness_iff.mp hI
  refine galeEvenness_iff.mpr
    ⟨by rw [Finset.card_image_of_injective _ r.injective, hI'.1], fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
  by_cases hzn : zn ∈ I
  · have h0I : (0 : Fin (M + 1)) ∈ I.image r :=
      Finset.mem_image.mpr ⟨zn, hzn, by simp [hr_app, hznm]⟩
    have hcnt (j : Fin (M + 1)) (hj : j ∉ I.image r) :
        ((I.image r).filter (j < ·)).card + 1 = (I.filter (r⁻¹ j < ·)).card ∧ r⁻¹ j ∉ I := by
      have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj ((Fin.ext (by rw [h]; rfl) : j = 0) ▸ h0I)
      have hj' := notMem_image_perm r I hj
      have hsub : r⁻¹ j < zn := lt_of_le_of_ne (Nat.le_pred_of_lt (r⁻¹ j).2) fun h ↦ hj' (h ▸ hzn)
      rw [hflt_pos hj hj0, Finset.card_image_of_injective _ r.injective,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hzn, hsub⟩)]
      exact ⟨Nat.sub_add_cancel (Finset.card_pos.mpr ⟨zn, Finset.mem_filter.mpr ⟨hzn, hsub⟩⟩), hj'⟩
    obtain ⟨h1, h1'⟩ := hcnt j₁ hj₁; obtain ⟨h2, h2'⟩ := hcnt j₂ hj₂
    rw [show ((I.image r).filter (j₁ < ·)).card = (I.filter (r⁻¹ j₁ < ·)).card - 1 by omega,
      show ((I.image r).filter (j₂ < ·)).card = (I.filter (r⁻¹ j₂ < ·)).card - 1 by omega,
      Nat.even_sub (by omega), Nat.even_sub (by omega)]
    simp only [Nat.not_even_one, iff_false]; exact (hI'.2 (r⁻¹ j₁) h1' (r⁻¹ j₂) h2').not
  · have hje (j : Fin (M + 1)) (hj : j ∉ I.image r) : Even ((I.image r).filter (j < ·)).card := by
      by_cases hj0 : j = 0
      · subst hj0; rw [Finset.filter_true_of_mem fun i hi ↦ lt_of_le_of_ne (Fin.zero_le i)
          fun h ↦ hj (h ▸ hi), Finset.card_image_of_injective _ r.injective, hI'.1]; exact hd
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
        rw [hflt_pos hj hjpos, Finset.erase_eq_of_notMem fun h ↦ hzn (Finset.mem_filter.mp h).1,
          Finset.card_image_of_injective _ r.injective]
        exact (hI'.2 (r⁻¹ j) (notMem_image_perm r I hj) zn hzn).mpr <| by
          rw [show zn = ⟨M + 1 - 1, by omega⟩ from rfl,
            filter_gt_last I (Nat.succ_pos M), Finset.card_empty]; exact Even.zero
    exact ⟨fun _ ↦ hje j₂ hj₂, fun _ ↦ hje j₁ hj₁⟩

private lemma rotPerm_eq_finRotate (M : ℕ) : rotPerm M = finRotate (M + 1) := by
  refine Equiv.Perm.ext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [rotPerm]
  · change (if _ : j.1 < M then (⟨j.1 + 1, by omega⟩ : Fin (M + 1)) else 0) =
      finRotate (M + 1) j.castSucc
    split_ifs; · simp [Fin.ext_iff]
    · exact absurd j.isLt (by assumption)

private lemma rotPerm_pow_val (M : ℕ) : ∀ (k : ℕ), k ≤ M + 1 → ∀ (i : Fin (M + 1)),
    ((rotPerm M ^ k) i).1 = if i.1 + k < M + 1 then i.1 + k else i.1 + k - (M + 1) := by
  intro k
  induction k with
  | zero => intro _ i; simp only [pow_zero, Equiv.Perm.one_apply, add_zero, i.2, ↓reduceIte]
  | succ k ih =>
    intro hk i
    have hr_app (x : Fin (M + 1)) :
        rotPerm M x = if _ : x.1 < M then ⟨x.1 + 1, by omega⟩ else 0 := rfl
    rw [pow_succ', Equiv.Perm.mul_apply, hr_app]
    have h := ih (by omega) i
    have hltM := ((rotPerm M ^ k) i).2
    split_ifs at h ⊢ <;> simp_all <;> omega

private lemma cyclicPolytopeAutEvenGe_closure {d M : ℕ} (hd2 : 2 ≤ d) (hd : Even d)
    (hdM : d + 3 ≤ M + 1) :
    let r := rotPerm M; let hr_mem := rotPerm_mem_cyclicPolytopeAut (M := M) hd
    let s : cyclicPolytopeAut d (M + 1) := ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d (M + 1)⟩
    let t : cyclicPolytopeAut d (M + 1) :=
      ⟨Fin.revPerm * r, (cyclicPolytopeAut d (M + 1)).mul_mem s.2 hr_mem⟩
    Subgroup.closure ({s, t} : Set (cyclicPolytopeAut d (M + 1))) = ⊤ := by
  intro r hr_mem s t
  have hr_app (i : Fin (M + 1)) : r i = if _ : i.1 < M then ⟨i.1 + 1, by omega⟩ else 0 := rfl
  rw [eq_top_iff]; intro σ _
  have hrmem : (⟨r, hr_mem⟩ : cyclicPolytopeAut d (M + 1)) ∈ Subgroup.closure {s, t} := by
    rw [show (⟨r, hr_mem⟩ : cyclicPolytopeAut d (M + 1)) = s * t from
      Subtype.ext (by ext; simp [s, t])]
    exact (Subgroup.closure _).mul_mem
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hsmem : s ∈ Subgroup.closure ({s, t} : Set (cyclicPolytopeAut d (M + 1))) :=
    Subgroup.subset_closure (by simp)
  let a := (σ.1 0).1; let k := if a = 0 then 0 else M + 1 - a
  let τ : cyclicPolytopeAut d (M + 1) := ⟨r, hr_mem⟩ ^ k * σ
  have hτ0 : τ.1 0 = 0 := Fin.ext <| by
    change ((r ^ k) (σ.1 0)).1 = 0; rw [rotPerm_pow_val M k (by dsimp [k]; split_ifs <;> omega)]
    dsimp [a, k]; split_ifs <;> omega
  obtain ⟨m, hm⟩ := hd
  obtain ⟨ψ, hψ_app, hψ⟩ := pathGaleEven_restrict_succ (m := m) hτ0 fun K hK ↦ by
    have h2m : 2 * m = d := by omega
    rw [h2m]; exact (mem_cyclicPolytopeAut_iff.mp τ.2) K (h2m ▸ pathGaleEven_to_gale hK)
  have hτ_mem : τ ∈ Subgroup.closure {s, t} := by
    rcases perm_pathGaleEven_eq_one_or_rev (by omega : 1 ≤ m) (by omega : 2 * m + 2 ≤ M)
        ψ hψ with h1 | hrev
    · have hτ1 : τ = 1 := Subtype.ext (Equiv.Perm.ext fun i ↦ Fin.cases hτ0 (fun j ↦ by
        have h1j := congrArg (fun p : Equiv.Perm _ ↦ p j) h1; rw [← hψ_app j, h1j]; rfl) i)
      exact hτ1 ▸ (Subgroup.closure _).one_mem
    · have hrst : (⟨r, hr_mem⟩ : cyclicPolytopeAut d (M + 1)) * s * τ = 1 :=
        Subtype.ext (Equiv.Perm.ext fun i ↦ Fin.cases (by simp [hτ0, s, hr_app]) (fun j ↦ by
          have hrevj := congrArg (fun p : Equiv.Perm _ ↦ p j) hrev
          simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, s,
            Subgroup.coe_one, Equiv.Perm.one_apply]
          rw [← hψ_app j, hrevj]; simp only [Fin.revPerm_apply]; rw [hr_app]
          split_ifs with hlt
          · exact Fin.ext (by simp [Fin.val_rev]; omega)
          · exfalso; simp [Fin.val_rev] at hlt; omega) i)
      have hinv := (Subgroup.closure _).mul_mem ((Subgroup.closure _).inv_mem
        ((Subgroup.closure _).mul_mem hrmem hsmem)) (hrst ▸ (Subgroup.closure _).one_mem)
      simpa [mul_assoc] using hinv
  have := (Subgroup.closure _).mul_mem
    ((Subgroup.closure _).inv_mem ((Subgroup.closure _).pow_mem hrmem k)) hτ_mem
  simpa [τ, mul_assoc] using this

private noncomputable def cyclicPolytopeAutEvenGeEquivAux {d M : ℕ} (hd2 : 2 ≤ d) (hd : Even d)
    (hdM : d + 3 ≤ M + 1) : cyclicPolytopeAut d (M + 1) ≃* DihedralGroup (M + 1) := by
  let r := rotPerm M; have hr_mem := rotPerm_mem_cyclicPolytopeAut (M := M) hd
  let s : cyclicPolytopeAut d (M + 1) := ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d (M + 1)⟩
  let t : cyclicPolytopeAut d (M + 1) :=
    ⟨Fin.revPerm * r, (cyclicPolytopeAut d (M + 1)).mul_mem s.2 hr_mem⟩
  have hr_app (i : Fin (M + 1)) : r i = if _ : i.1 < M then ⟨i.1 + 1, by omega⟩ else 0 := rfl
  have hord : orderOf (s * t) = M + 1 := by
    have hst : (s * t).1 = r := by ext i; simp [s, t]
    rw [← Subgroup.orderOf_coe, hst]
    exact orderOf_eq_of_pow_and_pow_div_prime (Equiv.Perm.ext fun i ↦ Fin.ext (by
        rw [rotPerm_pow_val M (M + 1) le_rfl i]
        simp [show ¬ i.1 + (M + 1) < M + 1 by omega]))
      fun p hp hpn heq ↦ by
        have h0 := congrArg (fun σ : Equiv.Perm (Fin (M + 1)) ↦ (σ 0).1) heq
        have hlt' : (M + 1) / p < M + 1 := Nat.div_lt_self (Nat.succ_pos M) hp.one_lt
        rw [rotPerm_pow_val M _ (Nat.div_le_self _ _) 0] at h0
        simp only [Fin.val_zero, zero_add, hlt', ↓reduceIte, Equiv.Perm.one_apply] at h0
        exact absurd h0 (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos M) hpn) hp.pos).ne'
  have hs : s * s = 1 := Subtype.ext (Equiv.Perm.ext fun i ↦ by simp [s])
  have ht : t * t = 1 := Subtype.ext (Equiv.Perm.ext fun i ↦ Fin.ext <| by
    change ((r (Fin.revPerm (r i))).rev).1 = i.1; rw [Fin.val_rev]
    by_cases h1 : i.1 < M
    · have hlt : (⟨i.1 + 1, by omega⟩ : Fin (M + 1)).rev.1 < M := by simp [Fin.val_rev]; omega
      rw [show r i = ⟨i.1 + 1, by omega⟩ by simp [hr_app, h1], Fin.revPerm_apply, hr_app]
      split_ifs; simp [Fin.val_rev]; omega
    · have hnot : ¬ (0 : Fin (M + 1)).rev.1 < M := by simp
      have hiM : i.1 = M := by have := i.2; omega
      rw [show r i = 0 by simp [hr_app, h1], Fin.revPerm_apply, hr_app]; split_ifs; simp; omega)
  have hs1 : s ≠ 1 := fun h ↦ absurd (congrArg (fun p : cyclicPolytopeAut d (M + 1) ↦ (p.1 0).1) h)
    (by have := hdM; simp [s]; omega)
  have ht1 : t ≠ 1 := fun h ↦ absurd (congrArg (fun p : cyclicPolytopeAut d (M + 1) ↦ (p.1 0).1) h)
    (by simp only [t, hr_app, Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply,
          Subgroup.coe_one, Equiv.Perm.one_apply]; split_ifs <;> simp [Fin.val_rev] <;> omega)
  have hgen : Subgroup.closure ({s, t} : Set (cyclicPolytopeAut d (M + 1))) = ⊤ :=
    cyclicPolytopeAutEvenGe_closure hd2 hd hdM
  exact (TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hord hgen).symm

/-- For even `d ≥ 2` and `n ≥ d + 3`, `cyclicPolytopeAut d n ≃* DihedralGroup n`. -/
noncomputable def cyclicPolytopeAutEvenGeEquiv {d n : ℕ} (hd2 : 2 ≤ d) (hd : Even d)
    (hdn : d + 3 ≤ n) : cyclicPolytopeAut d n ≃* DihedralGroup n := by
  rcases n with _ | M; · omega
  exact cyclicPolytopeAutEvenGeEquivAux hd2 hd hdn

/-- For even `d ≥ 2` and `n ≥ d + 3`, `cyclicPolytopeAut d n` is generated by `Fin.revPerm` and
`finRotate n`. -/
theorem cyclicPolytopeAut_even_ge_le_closure {d n : ℕ} (hd2 : 2 ≤ d) (hd : Even d)
    (hdn : d + 3 ≤ n) :
    cyclicPolytopeAut d n ≤
      Subgroup.closure ({Fin.revPerm, finRotate n} : Set (Equiv.Perm (Fin n))) := by
  rcases n with _ | M; · omega
  intro σ hσ
  let r := rotPerm M; let hr_mem := rotPerm_mem_cyclicPolytopeAut (M := M) hd
  let s : cyclicPolytopeAut d (M + 1) := ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d (M + 1)⟩
  let t : cyclicPolytopeAut d (M + 1) :=
    ⟨Fin.revPerm * r, (cyclicPolytopeAut d (M + 1)).mul_mem s.2 hr_mem⟩
  have hmem : (⟨σ, hσ⟩ : cyclicPolytopeAut d (M + 1)) ∈ Subgroup.closure {s, t} :=
    (Subgroup.eq_top_iff' (Subgroup.closure {s, t})).mp
      (cyclicPolytopeAutEvenGe_closure hd2 hd hdn) ⟨σ, hσ⟩
  have hmap : σ ∈ Subgroup.map (cyclicPolytopeAut d (M + 1)).subtype (Subgroup.closure {s, t}) :=
    Subgroup.mem_map.mpr ⟨⟨σ, hσ⟩, hmem, rfl⟩
  rw [MonoidHom.map_closure, Subgroup.coe_subtype] at hmap
  refine (Subgroup.closure_le _).mpr ?_ hmap
  rintro x ⟨y, hy, rfl⟩
  rcases hy with rfl | rfl
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · refine (Subgroup.closure _).mul_mem (Subgroup.subset_closure (Set.mem_insert _ _)) ?_
    rw [show r = finRotate (M + 1) from rotPerm_eq_finRotate M]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma odd_gale_pair_inter_left {d n : ℕ} (hd : Odd d) {u v : Fin n} (huv : u < v)
    (ha1 : 1 ≤ u.1) (hle : d ≤ (if Even u.1 then u.1 - 1 else u.1) +
      2 * ((v.1 - u.1 - 1) / 2) + 2 * ((n - 1 - v.1) / 2)) :
    ∃ I : Finset (Fin n), GaleEvenness d n I ∧ u ∉ I ∧ v ∉ I := by
  let a := u.1; let b := v.1 - u.1 - 1; let A := if Even a then a - 1 else a
  have hA_o : Odd A := by
    dsimp [A]; split_ifs with he
    · obtain ⟨k, hk⟩ := he; exact ⟨k - 1, by omega⟩
    · exact Nat.not_even_iff_odd.mp he
  let s := if d ≤ A then d else A; let q := min ((d - s) / 2) (b / 2); let r := (d - s) / 2 - q
  have hs_eq : s + 2 * q + 2 * r = d := by
    obtain ⟨ka, hka⟩ := hA_o; obtain ⟨kd, hkd⟩ := hd; dsimp [s, q, r]; split_ifs <;> omega
  have hbounds : s ≤ a ∧ u.1 + 1 + 2 * q ≤ v.1 ∧ v.1 + 1 + 2 * r ≤ n := by
    have := Fin.lt_def.mp huv; have := v.2; dsimp [A, s, q, r] at *; split_ifs at * <;> omega
  let B1 := blk n 0 s; let B2 := blk n (u.1 + 1) (u.1 + 1 + 2 * q)
  let B3 := blk n (v.1 + 1) (v.1 + 1 + 2 * r)
  have hd12 : Disjoint B1 B2 := disjoint_blk (by omega)
  have hd123 : Disjoint (B1 ∪ B2) B3 :=
    Finset.disjoint_union_left.mpr ⟨disjoint_blk (by omega), disjoint_blk (by omega)⟩
  refine ⟨B1 ∪ B2 ∪ B3, galeEvenness_iff.mpr ⟨by
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    simp only [B1, B2, B3]; rw [card_blk (by omega), card_blk (by omega), card_blk hbounds.2.2]
    omega, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩,
    by simp only [B1, B2, B3, Finset.mem_union, blk, Finset.mem_filter, Finset.mem_univ, true_and]
       omega,
    by simp only [B1, B2, B3, Finset.mem_union, blk, Finset.mem_filter, Finset.mem_univ, true_and]
       omega⟩
  have hje (j : Fin n) (hj : j ∉ B1 ∪ B2 ∪ B3) : Even ((B1 ∪ B2 ∪ B3).filter (j < ·)).card := by
    have h1e : (B1.filter (j < ·)).card = 0 := Finset.card_eq_zero.mpr <|
      Finset.filter_eq_empty_iff.mpr fun i hi hji ↦ by
        have hj1 : j ∉ B1 := fun h ↦ hj (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        simp only [B1, blk, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj1
        exact not_lt_of_ge (by omega : i.1 ≤ j.1) (Fin.lt_def.mp hji)
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hd123.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_union, Finset.card_union_of_disjoint
      (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), h1e]
    exact (Even.zero.add (even_filter_gt_blk (by rw [Nat.add_sub_cancel_left]; exact even_two_mul q)
      (by omega) fun h ↦ hj (Finset.mem_union_left _ (Finset.mem_union_right _ h)))).add
      (even_filter_gt_blk (by rw [Nat.add_sub_cancel_left]; exact even_two_mul r) hbounds.2.2
      fun h ↦ hj (Finset.mem_union_right _ h))
  exact iff_of_true (hje j₁ hj₁) (hje j₂ hj₂)

private lemma odd_gale_pair_inter {d n : ℕ} (hd : Odd d) (hdn : d + 3 ≤ n)
    {u v : Fin n} (huv : u < v) (hne : u ≠ ⟨0, by omega⟩ ∨ v ≠ ⟨n - 1, by omega⟩) :
    ∃ I : Finset (Fin n), GaleEvenness d n I ∧ u ∉ I ∧ v ∉ I := by
  let a := u.1; let b := v.1 - u.1 - 1; let c := n - 1 - v.1
  let A := if Even a then a - 1 else a; let C := if Even c then c - 1 else c
  by_cases hc1 : 1 ≤ a ∧ d ≤ A + 2 * (b / 2) + 2 * (c / 2)
  · exact odd_gale_pair_inter_left hd huv hc1.1 hc1.2
  · have hc_ge : 1 ≤ c ∧ d ≤ C + 2 * (b / 2) + 2 * (a / 2) := by
      have ha_ne : a = 0 → 1 ≤ c := fun ha0 ↦ by
        rcases hne with h | h; · exact absurd (Fin.ext ha0) h
        · have : v.1 ≠ n - 1 := fun hv ↦ h (Fin.ext hv); omega
      obtain ⟨kd, hkd⟩ := hd; have := Fin.lt_def.mp huv; have := v.2
      simp only [A, C, Nat.even_iff] at hc1 ⊢; split_ifs at hc1 ⊢ <;> omega
    let u' := Fin.revPerm v; let v' := Fin.revPerm u
    have hle' : d ≤ (if Even u'.1 then u'.1 - 1 else u'.1) +
        2 * ((v'.1 - u'.1 - 1) / 2) + 2 * ((n - 1 - v'.1) / 2) := by
      have hu'v : u'.1 = c := by simp [u', c, Fin.val_rev]; omega
      have hv'u : v'.1 - u'.1 - 1 = b := by simp [u', v', b, Fin.val_rev]; omega
      have ha'v : n - 1 - v'.1 = a := by simp [v', a, Fin.val_rev]; omega
      rw [hv'u, ha'v, hu'v]; exact hc_ge.2
    obtain ⟨I, hI, huI, hvI⟩ := odd_gale_pair_inter_left hd (Fin.rev_lt_rev.mpr huv)
      (by simp [Fin.val_rev]; omega) hle'
    refine ⟨I.image Fin.revPerm,
      (mem_cyclicPolytopeAut_iff.mp (revPerm_mem_cyclicPolytopeAut d n)) I hI, ?_, ?_⟩
    · intro h; obtain ⟨k, hk, hke⟩ := Finset.mem_image.mp h
      exact hvI ((by simpa [v', Fin.revPerm_apply] using congrArg Fin.revPerm hke : k = u.rev) ▸ hk)
    · intro h; obtain ⟨k, hk, hke⟩ := Finset.mem_image.mp h
      exact huI ((by simpa [u', Fin.revPerm_apply] using congrArg Fin.revPerm hke : k = v.rev) ▸ hk)

private lemma odd_combAut_fix0n {d n : ℕ} (hd : Odd d) (hdn : d + 3 ≤ n)
    (g : cyclicPolytopeAut d n) :
    g.1 ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨ g.1 ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  have hne_or (I : Finset (Fin n)) (hI : GaleEvenness d n I) : z0 ∈ I ∨ zn ∈ I := by
    by_contra h; push Not at h
    have hI' := galeEvenness_iff.mp hI
    have h1 : (I.filter (z0 < ·)).card = d := by rw [filter_gt_zero I (by omega) h.1, hI'.1]
    have h2 : (I.filter (zn < ·)).card = 0 := by rw [filter_gt_last I (by omega), Finset.card_empty]
    exact Nat.not_even_iff_odd.mpr hd (h1 ▸ (hI'.2 z0 h.1 zn h.2).mpr (h2 ▸ Even.zero))
  by_contra hbad; push Not at hbad; let u := (g.1)⁻¹ z0; let v := (g.1)⁻¹ zn
  have huv : u ≠ v := fun h ↦ by
    have := g.1.symm.injective h; simp [z0, zn, Fin.ext_iff] at this; omega
  have hu_ne : u ≠ z0 := fun h ↦ hbad.1 (by simpa [u] using (congrArg g.1 h).symm)
  have hv_ne : v ≠ z0 := fun h ↦ hbad.2 (by simpa [v] using (congrArg g.1 h).symm)
  obtain ⟨I, hI, huI, hvI⟩ : ∃ I : Finset (Fin n), GaleEvenness d n I ∧ u ∉ I ∧ v ∉ I := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact odd_gale_pair_inter hd hdn h (Or.inl hu_ne)
    · obtain ⟨I, hI, hvI, huI⟩ := odd_gale_pair_inter hd hdn h (Or.inl hv_ne)
      exact ⟨I, hI, huI, hvI⟩
  rcases hne_or _ ((mem_cyclicPolytopeAut_iff.mp g.2) I hI) with h | h <;>
    obtain ⟨k, hk, hke⟩ := Finset.mem_image.mp h
  · exact huI (by simpa [u, ← hke] using hk)
  · exact hvI (by simpa [v, ← hke] using hk)

private lemma odd_combAut_of_fix0 {d n : ℕ} (hd2 : 2 ≤ d) (hd : Odd d) (hdn : d + 3 ≤ n)
    (τ : cyclicPolytopeAut d n) (hτ0 : τ.1 ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hτn : τ.1 ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    τ.1 = 1 ∨ τ.1 = Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ * Fin.revPerm := by
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  let sw := Equiv.swap z0 zn; obtain ⟨kd, hkd⟩ := hd; let m := (d - 1) / 2
  let e : Fin (n - 2) ≃ {i : Fin n // i ≠ z0 ∧ i ≠ zn} :=
    { toFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, fun h ↦ by simp [z0, Fin.ext_iff] at h,
        fun h ↦ by simp [zn, Fin.ext_iff] at h; omega⟩
      invFun := fun i ↦ ⟨i.1.1 - 1, by
        have := Fin.val_ne_of_ne i.2.1; have := Fin.val_ne_of_ne i.2.2
        simp [z0, zn] at this ⊢; omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun i ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel
        (Nat.pos_of_ne_zero (by simpa [z0] using Fin.val_ne_of_ne i.2.1)))) }
  let ι : Fin (n - 2) → Fin n := fun i ↦ (e i).1
  have hι_sm : StrictMono ι := fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_right hab 1)
  have hz0' : τ.1 z0 = z0 := hτ0; have hzn' : τ.1 zn = zn := hτn
  let ψ : Equiv.Perm (Fin (n - 2)) := e.symm.permCongr (τ.1.subtypePerm fun i ↦ by
    nth_rw 1 [← hz0']; nth_rw 1 [← hzn']; simp only [τ.1.injective.ne_iff])
  have hι_ψ (i : Fin (n - 2)) : ι (ψ i) = τ.1 (ι i) := by
    simp [ι, ψ, Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply]
  have hψ : ∀ K, PathGaleEven m (n - 2) K → PathGaleEven m (n - 2) (K.image ψ) := fun K hK ↦ by
    let I := insert z0 (K.image ι)
    have hz0K : z0 ∉ K.image ι := fun h ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
      have := congrArg Fin.val ha; simp [ι, e, z0] at this
    have hflt_eq (S : Finset (Fin (n - 2))) (j' : Fin (n - 2)) :
        ((insert z0 (S.image ι)).filter (ι j' < ·)).card = (S.filter (j' < ·)).card := by
      have heq : (insert z0 (S.image ι)).filter (ι j' < ·) = (S.image ι).filter (ι j' < ·) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hm, hy⟩ ↦ ⟨hm.elim (fun h ↦ by
          subst h; exfalso; rw [Fin.lt_def] at hy; simp [z0, ι, e] at hy) id, hy⟩,
          fun ⟨hm, hy⟩ ↦ ⟨Or.inr hm, hy⟩⟩
      rw [heq, card_filter_gt_image_of_strictMono hι_sm]
    have hIG : GaleEvenness d n I := galeEvenness_iff.mpr ⟨by
      rw [Finset.card_insert_of_notMem hz0K, Finset.card_image_of_injective _ hι_sm.injective, hK.1]
      omega, fun j₁ hj₁ j₂ hj₂ ↦ by
      have hj_even (j : Fin n) (hj : j ∉ I) : Even (I.filter (j < ·)).card := by
        have hj0 : j ≠ z0 := fun h ↦ hj (h ▸ Finset.mem_insert_self _ _)
        by_cases hjn : j = zn
        · subst hjn; rw [filter_gt_last I (by omega), Finset.card_empty]; exact Even.zero
        · let j' := e.symm ⟨j, hj0, hjn⟩
          have hj'eq : ι j' = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj0, hjn⟩)
          rw [← hj'eq, hflt_eq]
          exact Nat.even_iff.mpr (hK.2 j' fun h ↦ hj (Finset.mem_insert_of_mem
            (hj'eq ▸ Finset.mem_image_of_mem _ h)))
      exact iff_of_true (hj_even j₁ hj₁) (hj_even j₂ hj₂)⟩
    have hIG' := galeEvenness_iff.mp ((mem_cyclicPolytopeAut_iff.mp τ.2) I hIG)
    have hIimg : I.image τ.1 = insert z0 ((K.image ψ).image ι) := by
      ext y; simp only [I, Finset.mem_image, Finset.mem_insert]
      exact ⟨by rintro ⟨w, rfl | ⟨a, ha, rfl⟩, rfl⟩; · exact Or.inl hτ0
                exact Or.inr ⟨ψ a, ⟨a, ha, rfl⟩, hι_ψ a⟩,
        by rintro (rfl | ⟨b, ⟨a, ha, rfl⟩, rfl⟩); · exact ⟨z0, Or.inl rfl, hτ0⟩
           exact ⟨ι a, Or.inr ⟨a, ha, rfl⟩, (hι_ψ a).symm⟩⟩
    have hzn_not : zn ∉ I.image τ.1 := by
      rw [hIimg, Finset.mem_insert, not_or]; refine ⟨by simp [z0, zn, Fin.ext_iff]; omega, ?_⟩
      intro h; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
      have := congrArg Fin.val ha; simp [ι, e, zn] at this; omega
    refine ⟨by rw [Finset.card_image_of_injective _ ψ.injective, hK.1], fun j hj ↦ ?_⟩
    have hιj : ι j ∉ I.image τ.1 := by
      rw [hIimg, Finset.mem_insert, not_or]; refine ⟨by simp [z0, ι, e], ?_⟩
      intro h; obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp h; exact hj (hι_sm.injective hai ▸ ha)
    have hiff := hIG'.2 (ι j) hιj zn hzn_not
    rw [hIimg, hflt_eq, filter_gt_last _ (by omega), Finset.card_empty] at hiff
    exact Nat.even_iff.mp (hiff.mpr Even.zero)
  rcases perm_pathGaleEven_eq_one_or_rev (by omega : 1 ≤ m) (by omega : 2 * m + 2 ≤ n - 2)
      ψ hψ with h1 | hrev
  · left; refine Equiv.Perm.ext fun i ↦ ?_
    rcases eq_or_ne i z0 with rfl | hi0; · exact hτ0
    rcases eq_or_ne i zn with rfl | hin; · exact hτn
    have hj : ι (e.symm ⟨i, hi0, hin⟩) = i := congrArg Subtype.val (e.apply_symm_apply _)
    rw [← hj, ← hι_ψ, h1]; rfl
  · right; refine Equiv.Perm.ext fun i ↦ ?_
    have hr0 : Fin.revPerm z0 = zn := revPerm_zero (by omega)
    have hrn : Fin.revPerm zn = z0 := revPerm_last (by omega)
    rcases eq_or_ne i z0 with rfl | hi0
    · rw [Equiv.Perm.mul_apply, hz0', hr0, Equiv.swap_apply_right]
    rcases eq_or_ne i zn with rfl | hin
    · rw [Equiv.Perm.mul_apply, hzn', hrn, Equiv.swap_apply_left]
    have hj : ι (e.symm ⟨i, hi0, hin⟩) = i := congrArg Subtype.val (e.apply_symm_apply _)
    rw [← hj, ← hι_ψ, hrev]
    have hri0 : Fin.revPerm (ι (e.symm ⟨i, hi0, hin⟩)) ≠ z0 := fun h ↦ hin <| Fin.ext (by
      have := congrArg Fin.val h; simp [ι, e, z0, zn, Fin.val_rev] at this ⊢; omega)
    have hrin : Fin.revPerm (ι (e.symm ⟨i, hi0, hin⟩)) ≠ zn := fun h ↦ hi0 <| Fin.ext (by
      have := congrArg Fin.val h; simp [ι, e, z0, zn, Fin.val_rev] at this ⊢; omega)
    have hi0' : i.1 ≠ 0 := by simpa [z0] using Fin.val_ne_of_ne hi0
    have hin' : i.1 ≠ n - 1 := by simpa [zn] using Fin.val_ne_of_ne hin
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hri0 hrin]
    exact Fin.ext (by simp [ι, e, Fin.revPerm_apply, Fin.val_rev]; omega)

/-- For odd `d ≥ 2` and `n ≥ d + 3`, `cyclicPolytopeAut d n ≃* ZMod 2 × ZMod 2`. -/
noncomputable def cyclicPolytopeAutOddGeEquiv {d n : ℕ} (hd2 : 2 ≤ d) (hd : Odd d)
    (hdn : d + 3 ≤ n) :
    cyclicPolytopeAut d n ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := by
  have : NeZero n := ⟨by omega⟩
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩; let sw := Equiv.swap z0 zn
  have hsw {a : Fin n} (h0 : a ≠ z0) (h1 : a ≠ zn) : sw a = a := Equiv.swap_apply_of_ne_of_ne h0 h1
  let s₁ : cyclicPolytopeAut d n := ⟨sw, swap_zero_last_mem_cyclicPolytopeAut hd (by omega)⟩
  let r₁ : cyclicPolytopeAut d n := ⟨Fin.revPerm, revPerm_mem_cyclicPolytopeAut d n⟩
  let eval2 (x : Multiplicative (ZMod 2)) (g : cyclicPolytopeAut d n) := if x = 1 then 1 else g
  have hs₁2 : s₁ * s₁ = 1 := Subtype.ext (Equiv.swap_mul_self _ _)
  have hr₁2 : r₁ * r₁ = 1 := Subtype.ext (Equiv.Perm.ext fun i ↦ by simp [r₁])
  have hr0 : Fin.revPerm z0 = zn := revPerm_zero (by omega)
  have hrn : Fin.revPerm zn = z0 := revPerm_last (by omega)
  have hcomm : s₁ * r₁ = r₁ * s₁ := Subtype.ext (Equiv.Perm.ext fun i ↦ by
    rcases eq_or_ne i z0 with rfl | hi0; · simp [s₁, r₁, sw, hr0, hrn]
    rcases eq_or_ne i zn with rfl | hin; · simp [s₁, r₁, sw, hr0, hrn]
    have hri0 : Fin.revPerm i ≠ z0 := fun h ↦ hin (Fin.revPerm.injective (h.trans hrn.symm))
    have hrin : Fin.revPerm i ≠ zn := fun h ↦ hi0 (Fin.revPerm.injective (h.trans hr0.symm))
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, s₁, r₁,
      hsw hi0 hin, hsw hri0 hrin])
  have ho2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have ho_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have heval_mul (g : cyclicPolytopeAut d n) (hg : g * g = 1) (x y : Multiplicative (ZMod 2)) :
      eval2 (x * y) g = eval2 x g * eval2 y g := by
    rcases Multiplicative.eq_one_or_eq_ofAdd_one x with rfl | rfl <;>
      rcases Multiplicative.eq_one_or_eq_ofAdd_one y with rfl | rfl <;> simp [eval2, hg, ho2, ho_ne]
  let φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* cyclicPolytopeAut d n :=
    { toFun := fun p ↦ eval2 p.1 s₁ * eval2 p.2 r₁
      map_one' := by simp [eval2]
      map_mul' := fun p q ↦ by
        rw [Prod.fst_mul, Prod.snd_mul, heval_mul s₁ hs₁2, heval_mul r₁ hr₁2]
        have hc : eval2 p.2 r₁ * eval2 q.1 s₁ = eval2 q.1 s₁ * eval2 p.2 r₁ := by
          rcases Multiplicative.eq_one_or_eq_ofAdd_one p.2 with h1 | h1 <;>
            rcases Multiplicative.eq_one_or_eq_ofAdd_one q.1 with h2 | h2 <;>
              simp [h1, h2, eval2, hcomm]
        simp only [mul_assoc]; rw [← mul_assoc (eval2 p.2 r₁), hc, mul_assoc] }
  have hbij : Function.Bijective φ := by
    have hker (p1 p2 : Multiplicative (ZMod 2)) (hp : φ (p1, p2) = 1) : (p1, p2) = 1 := by
      let i1 : Fin n := ⟨1, by omega⟩
      have hr10 : Fin.revPerm i1 ≠ z0 := Fin.ne_of_val_ne (by simp [i1, z0, Fin.val_rev]; omega)
      have hr1n : Fin.revPerm i1 ≠ zn := Fin.ne_of_val_ne (by simp [i1, zn, Fin.val_rev]; omega)
      rcases Multiplicative.eq_one_or_eq_ofAdd_one p1 with rfl | rfl <;>
        rcases Multiplicative.eq_one_or_eq_ofAdd_one p2 with rfl | rfl
      · rfl
      · have h0 := congrArg (fun z : cyclicPolytopeAut d n ↦ (z.1 z0).1) hp
        simp [φ, eval2, ho_ne, r₁, z0] at h0; omega
      · have h0 := congrArg (fun z : cyclicPolytopeAut d n ↦ (z.1 z0).1) hp
        simp [φ, eval2, ho_ne, s₁, sw, zn, z0] at h0; omega
      · rw [show φ (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd 1) = s₁ * r₁ by
          simp [φ, eval2, ho_ne]] at hp
        have h1 := congrArg (fun z : cyclicPolytopeAut d n ↦ (z.1 i1).1) hp
        have hsr_i1 : ((s₁ * r₁).1 i1).1 = n - 2 := by
          change (sw (Fin.revPerm i1)).1 = n - 2; rw [hsw hr10 hr1n, Fin.revPerm_apply, Fin.val_rev]
        rw [hsr_i1] at h1; change n - 2 = i1.1 at h1; dsimp [i1] at h1; omega
    refine ⟨fun ⟨p1, p2⟩ ⟨q1, q2⟩ hpq ↦ eq_of_mul_inv_eq_one (hker (p1 * q1⁻¹) (p2 * q2⁻¹)
      (by rw [show (p1 * q1⁻¹, p2 * q2⁻¹) = (p1, p2) * (q1, q2)⁻¹ from rfl,
        map_mul, map_inv, hpq, mul_inv_cancel])), fun σ ↦ ?_⟩
    · let τ : cyclicPolytopeAut d n := if σ.1 z0 = z0 then σ else s₁ * σ
      have hτ0 : τ.1 z0 = z0 := by
        by_cases h : σ.1 z0 = z0; · simp [τ, h]
        · rw [show τ = s₁ * σ by simp [τ, h]]
          simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
          rcases odd_combAut_fix0n hd hdn σ with h' | h'; · exact absurd h' h
          · rw [h']; simp [s₁, sw, zn]
      have hτn : τ.1 zn = zn := by
        rcases odd_combAut_fix0n hd hdn (τ * r₁) with h | h
        · exfalso; have h1 : (τ * r₁).1 z0 = z0 := h
          rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
            show r₁.1 z0 = zn from hr0] at h1
          exact absurd (τ.1.injective (h1.trans hτ0.symm)) (by simp [z0, zn, Fin.ext_iff]; omega)
        · have h1 : (τ * r₁).1 z0 = zn := h
          rwa [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
            show r₁.1 z0 = zn from hr0] at h1
      have hτ_cases : τ = 1 ∨ τ = s₁ * r₁ :=
        (odd_combAut_of_fix0 hd2 hd hdn τ hτ0 hτn).imp Subtype.ext Subtype.ext
      let o : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
      by_cases hσ0 : σ.1 z0 = z0
      · rw [← show τ = σ by simp [τ, hσ0]]; rcases hτ_cases with h | h
        · exact ⟨(1, 1), by simp [φ, eval2, h]⟩
        · exact ⟨(o, o), by simp [φ, eval2, o, ho_ne, h]⟩
      · rw [show σ = s₁ * τ from by
          rw [show τ = s₁ * σ by simp [τ, hσ0], ← mul_assoc, hs₁2, one_mul]]
        rcases hτ_cases with h | h
        · exact ⟨(o, 1), by simp [φ, eval2, o, ho_ne, h]⟩
        · exact ⟨(1, o), by simp [φ, eval2, o, ho_ne, h, ← mul_assoc, hs₁2]⟩
  exact (MulEquiv.ofBijective φ hbij).symm

/-- Explicit four-element classification of `cyclicPolytopeAut d n` for odd `d ≥ 2` and
`n ≥ d + 3`. -/
theorem mem_cyclicPolytopeAut_odd_ge_iff {d n : ℕ} (hd2 : 2 ≤ d) (hd : Odd d)
    (hdn : d + 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ cyclicPolytopeAut d n ↔
      σ = 1 ∨ σ = Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ∨ σ = Fin.revPerm ∨
        σ = Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ * Fin.revPerm := by
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap z0 zn
  have hsw : sw ∈ cyclicPolytopeAut d n := swap_zero_last_mem_cyclicPolytopeAut hd (by omega)
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) ∈ cyclicPolytopeAut d n :=
    revPerm_mem_cyclicPolytopeAut d n
  refine ⟨fun hσ ↦ ?_, ?_⟩
  · let g : cyclicPolytopeAut d n := ⟨σ, hσ⟩
    let r : cyclicPolytopeAut d n := ⟨Fin.revPerm, hrev⟩
    let s : cyclicPolytopeAut d n := ⟨sw, hsw⟩
    let τ : cyclicPolytopeAut d n := if σ z0 = z0 then g else s * g
    have hτ0 : τ.1 z0 = z0 := by
      by_cases h : σ z0 = z0
      · simp [τ, g, h]
      · simp only [τ, h, ↓reduceIte, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
          s, g]
        rcases odd_combAut_fix0n hd hdn g with h' | h'
        · exact absurd h' h
        · rw [h']; exact Equiv.swap_apply_right z0 zn
    have hτn : τ.1 zn = zn := by
      have hr0 : Fin.revPerm z0 = zn := revPerm_zero (by omega)
      rcases odd_combAut_fix0n hd hdn (τ * r) with h | h
      · exfalso
        have h1 : τ.1 (Fin.revPerm z0) = z0 := h
        rw [hr0] at h1
        exact absurd (τ.1.injective (h1.trans hτ0.symm)) (by simp [z0, zn, Fin.ext_iff]; omega)
      · have h1 : τ.1 (Fin.revPerm z0) = zn := h
        rwa [hr0] at h1
    rcases odd_combAut_of_fix0 hd2 hd hdn τ hτ0 hτn with h1 | hsr
    · by_cases h : σ z0 = z0
      · left; simpa [τ, g, h] using h1
      · right; left; have h2 : sw * σ = 1 := by simpa [τ, s, g, h] using h1
        have hmul := congrArg (fun p ↦ sw * p) h2
        simpa [← mul_assoc, sw] using hmul
    · by_cases h : σ z0 = z0
      · right; right; right; simpa [τ, g, h] using hsr
      · right; right; left; have h2 : sw * σ = sw * Fin.revPerm := by
          simpa [τ, s, g, h, sw, z0, zn] using hsr
        exact mul_left_cancel h2
  · rintro (rfl | rfl | rfl | rfl)
    · exact (cyclicPolytopeAut d n).one_mem
    · exact hsw
    · exact hrev
    · exact (cyclicPolytopeAut d n).mul_mem hsw hrev

/-- **Kaibel–Wassmer classification (`thm:cyclaut`, L381–394)**: combinatorial automorphism group
of a cyclic `d`-polytope `P = convexHull ℝ (Set.range x)` (`2 ≤ d`, `d + 1 ≤ n`,
`IsPositiveMatrix x`). Fails for `d = 0, n ≥ 2` and `d = 1, n ≥ 4` (see
`README.md#formalization-notes` §10 and
`LowDimErrata.lean`). -/
theorem thm_cyclaut {d n : ℕ} (hd : 2 ≤ d) (hdn : d + 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsPositiveMatrix x) :
    let P := convexHull ℝ (Set.range x)
    (n = d + 1 → Nonempty (CombAut P ≃* Equiv.Perm (Fin n))) ∧
    (Even d → n = d + 2 →
      Nonempty (CombAut P ≃* TauCeti.WreathProduct (Equiv.Perm (Fin (n / 2))) (Fin 2))) ∧
    (Odd d → n = d + 2 →
      Nonempty (CombAut P ≃* Equiv.Perm (Fin ((n + 1) / 2)) × Equiv.Perm (Fin (n / 2)))) ∧
    (Even d → d + 3 ≤ n → Nonempty (CombAut P ≃* DihedralGroup n)) ∧
    (Odd d → d + 3 ≤ n →
      Nonempty (CombAut P ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  let e := combAutEquivCyclicPolytopeAut_of_isPositiveMatrix hd hdn hx
  exact ⟨by rintro rfl; exact ⟨e.trans (cyclicPolytopeAutSimplexEquiv d)⟩,
    by rintro he rfl; exact ⟨e.trans (cyclicPolytopeAutEvenSuccEquiv he)⟩,
    by rintro ho rfl; exact ⟨e.trans (cyclicPolytopeAutOddSuccEquiv ho)⟩,
    fun he hle ↦ ⟨e.trans (cyclicPolytopeAutEvenGeEquiv hd he hle)⟩,
    fun ho hle ↦ ⟨e.trans (cyclicPolytopeAutOddGeEquiv hd ho hle)⟩⟩

end KaibelWassmer

end Papers.arxiv_2412_11283
