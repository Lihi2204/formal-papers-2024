module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01211.GrassmannianRootsCompose

import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Uniqueness of Grassmannian Two-Cycle Compositions

Formalization of Lemma `lem:determined_order` and the $j = 1, j' = 2$ non-cycle block-swap
example in Section 3.2 of Stijn Cambie and Jun Yan, *Descents and inversions in powers of
permutations* (`arXiv:2408.01211v1`, lines 458–473).

## Main declarations

* `Papers.«arxiv-2408.01211».determined_order_same_or_swap`: for any two Grassmannian full cycles
  $\alpha \in \mathfrak{S}_r$ and $\beta \in \mathfrak{S}_s$ of length $\ge 2$, any two
  order-preserving shuffles producing Grassmannian compositions either coincide or (when $r = s$
  and $\alpha = \beta$) swap the two summands; in either case the composed permutations are equal.
* `Papers.«arxiv-2408.01211».determined_order` (`\label{lem:determined_order}`): for distinct
  Grassmannian cycles $\alpha, \beta$ of length $\ge 2$, there is at most one Grassmannian
  composition of $\alpha$ and $\beta$.
* `Papers.«arxiv-2408.01211».example_noncycle_block_swap`: concrete verification of the
  $j = 1, j' = 2$ block-swap construction on $\mathfrak{S}_6 \oplus \mathfrak{S}_3$ showing that
  $\alpha$ fails to be a single $6$-cycle.

## Source correspondence

- `main.tex` (`arXiv:2408.01211v1`, lines 458–473):
  - `\label{lem:determined_order}` (lines 458–468): `determined_order_same_or_swap`,
    `determined_order`.
  - Example (lines 470–473): `example_noncycle_block_swap`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv Equiv.Perm

private def partOneTag (r s t m : ℕ) : Fin r ⊕ Fin s → Bool
  | Sum.inl i => decide (i.val ≤ t)
  | Sum.inr j => decide (j.val ≤ m)

private def surpassLeft {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin (r + s)) (i : Fin r) : ℕ :=
  (e (Sum.inl i)).val - i.val

private def surpassRight {r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin (r + s)) (u : Fin s) : ℕ :=
  (e (Sum.inr u)).val - u.val

private lemma val_le_inl_of_isOrderShuffle {r s : ℕ} {e : Fin r ⊕ Fin s ≃ Fin (r + s)}
    (he : IsOrderShuffle e) (i : Fin r) :
    i.val ≤ (e (Sum.inl i)).val ∧ (e (Sum.inl i)).val ≤ i.val + s := by
  have hlow : ∀ k : ℕ, (hk : k < r) → k ≤ (e (Sum.inl ⟨k, hk⟩)).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hstep : (e (Sum.inl ⟨k, by omega⟩)).val < (e (Sum.inl ⟨k + 1, hk⟩)).val :=
        he.1 (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have := ih (by omega)
      omega
  have hhigh : ∀ d : ℕ, (hd : i.val + d < r) →
      (e (Sum.inl i)).val + d ≤ (e (Sum.inl ⟨i.val + d, hd⟩)).val := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hstep : (e (Sum.inl ⟨i.val + d, by omega⟩)).val <
          (e (Sum.inl ⟨i.val + (d + 1), hd⟩)).val :=
        he.1 (Fin.lt_def.mpr (by dsimp; omega))
      have := ih (by omega)
      omega
  refine ⟨hlow i.val i.isLt, ?_⟩
  have hlast := hhigh (r - 1 - i.val) (by omega)
  have hlt := (e (Sum.inl ⟨i.val + (r - 1 - i.val), by omega⟩)).isLt
  omega

private lemma val_le_inr_of_isOrderShuffle {r s : ℕ} {e : Fin r ⊕ Fin s ≃ Fin (r + s)}
    (he : IsOrderShuffle e) (u : Fin s) :
    u.val ≤ (e (Sum.inr u)).val ∧ (e (Sum.inr u)).val ≤ u.val + r := by
  simpa [Nat.add_comm r s] using
    val_le_inl_of_isOrderShuffle (e := (Equiv.sumComm (Fin s) (Fin r)).trans
      (e.trans (finCongr (Nat.add_comm r s)))) ⟨he.2, he.1⟩ u

private lemma inr_lt_inl_iff_lt_surpassLeft {r s : ℕ} {e : Fin r ⊕ Fin s ≃ Fin (r + s)}
    (he : IsOrderShuffle e) (i : Fin r) (u : Fin s) :
    e (Sum.inr u) < e (Sum.inl i) ↔ u.val < surpassLeft e i := by
  let S : Finset (Fin s) := Finset.univ.filter fun u' : Fin s ↦ e (Sum.inr u') < e (Sum.inl i)
  have hcard_eq : (e (Sum.inl i)).val = i.val + S.card := by
    have hIio : (Finset.Iio (e (Sum.inl i))).card = (e (Sum.inl i)).val := Fin.card_Iio _
    have hdisj : Disjoint ((Finset.Iio i).image (Sum.inl : Fin r → Fin r ⊕ Fin s))
        (S.image (Sum.inr : Fin s → Fin r ⊕ Fin s)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨u', _, h⟩ := Finset.mem_image.mp hx2
      exact Sum.inr_ne_inl h
    have hsplit : (Finset.Iio (e (Sum.inl i))).card = (Finset.Iio i).card + S.card := by
      rw [← Finset.card_image_of_injective _ (Sum.inl_injective : Function.Injective
            (Sum.inl : Fin r → Fin r ⊕ Fin s)),
        ← Finset.card_image_of_injective _ (Sum.inr_injective : Function.Injective
            (Sum.inr : Fin s → Fin r ⊕ Fin s)),
        ← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_nbij e.symm ?_ e.symm.injective.injOn ?_
      · intro z hz
        have hlt : z < e (Sum.inl i) := Finset.mem_Iio.mp (Finset.mem_coe.mp hz)
        rcases hy : e.symm z with i' | u'
        · have hez : e (Sum.inl i') = z := by rw [← hy, e.apply_symm_apply]
          have hlt' : e (Sum.inl i') < e (Sum.inl i) := by rwa [← hez] at hlt
          exact Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
            ⟨i', Finset.mem_Iio.mpr ((he.1.lt_iff_lt).mp hlt'), rfl⟩)))
        · have hez : e (Sum.inr u') = z := by rw [← hy, e.apply_symm_apply]
          have hlt' : e (Sum.inr u') < e (Sum.inl i) := by rwa [← hez] at hlt
          exact Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
            ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, rfl⟩)))
      · intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx1 | hx2
        · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hx1
          exact ⟨e (Sum.inl i'), Finset.mem_coe.mpr (Finset.mem_Iio.mpr
            (he.1 (Finset.mem_Iio.mp hi'))), e.symm_apply_apply _⟩
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hx2
          exact ⟨e (Sum.inr u'), Finset.mem_coe.mpr (Finset.mem_Iio.mpr
            (Finset.mem_filter.mp hu').2), e.symm_apply_apply _⟩
    rw [hIio, Fin.card_Iio] at hsplit
    exact hsplit
  have hsurp : surpassLeft e i = S.card := by dsimp only [surpassLeft]; omega
  rw [hsurp]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Finset.Iic u ⊆ S := fun u' hu' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (he.2.monotone (Finset.mem_Iic.mp hu')) hlt⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · by_contra hnot
    have hsub : S ⊆ Finset.Iio u := fun u' hu' ↦ Finset.mem_Iio.mpr <| by
      by_contra hge
      have hle' := he.2.monotone (not_lt.mp hge)
      exact hnot (lt_of_le_of_lt hle' (Finset.mem_filter.mp hu').2)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

private lemma inl_lt_inr_iff_lt_surpassRight {r s : ℕ} {e : Fin r ⊕ Fin s ≃ Fin (r + s)}
    (he : IsOrderShuffle e) (i : Fin r) (u : Fin s) :
    e (Sum.inl i) < e (Sum.inr u) ↔ i.val < surpassRight e u := by
  simpa [surpassRight, surpassLeft] using
    inr_lt_inl_iff_lt_surpassLeft (e := (Equiv.sumComm (Fin s) (Fin r)).trans
      (e.trans (finCongr (Nat.add_comm r s)))) ⟨he.2, he.1⟩ u i

private lemma lt_surpassLeft_iff_surpassRight_le {r s : ℕ} {e : Fin r ⊕ Fin s ≃ Fin (r + s)}
    (he : IsOrderShuffle e) (i : Fin r) (u : Fin s) :
    u.val < surpassLeft e i ↔ surpassRight e u ≤ i.val := by
  rw [← inr_lt_inl_iff_lt_surpassLeft he]
  constructor
  · intro hlt
    by_contra hgt
    have hlt' := (inl_lt_inr_iff_lt_surpassRight he i u).mpr (Nat.lt_of_not_le hgt)
    exact lt_asymm hlt hlt'
  · intro hle
    by_contra hnot
    have hlt' : e (Sum.inl i) < e (Sum.inr u) :=
      lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦ Sum.inl_ne_inr (e.injective h))
    have := (inl_lt_inr_iff_lt_surpassRight he i u).mp hlt'
    omega

private lemma eq_of_surpassLeft_eq {r s : ℕ} {e₁ e₂ : Fin r ⊕ Fin s ≃ Fin (r + s)}
    (he₁ : IsOrderShuffle e₁) (he₂ : IsOrderShuffle e₂)
    (hsurp : ∀ i : Fin r, surpassLeft e₁ i = surpassLeft e₂ i) : e₁ = e₂ := by
  have hinl : ∀ i : Fin r, e₁ (Sum.inl i) = e₂ (Sum.inl i) := fun i ↦ by
    have h1 := (val_le_inl_of_isOrderShuffle he₁ i).1
    have h2 := (val_le_inl_of_isOrderShuffle he₂ i).1
    have hs := hsurp i
    dsimp only [surpassLeft] at hs
    exact Fin.ext (by omega)
  have hinr : ∀ u : Fin s, e₁ (Sum.inr u) = e₂ (Sum.inr u) := fun u ↦ by
    have h1 := (val_le_inr_of_isOrderShuffle he₁ u).1
    have h2 := (val_le_inr_of_isOrderShuffle he₂ u).1
    have hw : surpassRight e₁ u = surpassRight e₂ u := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt_r : surpassRight e₁ u < r := lt_of_lt_of_le hlt (by
          have := (val_le_inr_of_isOrderShuffle he₂ u).2; dsimp [surpassRight]; omega)
        let i : Fin r := ⟨surpassRight e₁ u, hlt_r⟩
        have hle1 : surpassRight e₁ u ≤ i.val := le_rfl
        have hnot2 : ¬ surpassRight e₂ u ≤ i.val := by dsimp [i]; omega
        rw [← lt_surpassLeft_iff_surpassRight_le he₁, hsurp i,
          lt_surpassLeft_iff_surpassRight_le he₂] at hle1
        exact hnot2 hle1
      · have hlt_r : surpassRight e₂ u < r := lt_of_lt_of_le hgt (by
          have := (val_le_inr_of_isOrderShuffle he₁ u).2; dsimp [surpassRight]; omega)
        let i : Fin r := ⟨surpassRight e₂ u, hlt_r⟩
        have hle2 : surpassRight e₂ u ≤ i.val := le_rfl
        have hnot1 : ¬ surpassRight e₁ u ≤ i.val := by dsimp [i]; omega
        rw [← lt_surpassLeft_iff_surpassRight_le he₂, ← hsurp i,
          lt_surpassLeft_iff_surpassRight_le he₁] at hle2
        exact hnot1 hle2
    dsimp only [surpassRight] at hw
    exact Fin.ext (by omega)
  ext (i | u)
  · exact congrArg Fin.val (hinl i)
  · exact congrArg Fin.val (hinr u)

private lemma descentCount_permCongr_finCongr {m n : ℕ} (h : m = n) (π : Perm (Fin m)) :
    ((finCongr h).permCongr π).descentCount = π.descentCount := by
  subst h
  have h1 : (finCongr (rfl : m = m)).permCongr π = π := by ext x; simp
  rw [h1]

private lemma determined_order_parts_and_mono {r s : ℕ}
    {α : Perm (Fin (r + 2))} {β : Perm (Fin (s + 2))}
    (hα_fp : ∀ x, α x ≠ x) (hβ_fp : ∀ y, β y ≠ y)
    {t : Fin (r + 1)} (ht : α t.castSucc = Fin.last (r + 1)) (ht' : α t.succ = 0)
    {m : Fin (s + 1)} (hm : β m.castSucc = Fin.last (s + 1)) (hm' : β m.succ = 0)
    {e : Fin (r + 2) ⊕ Fin (s + 2) ≃ Fin ((r + 2) + (s + 2))}
    (he : IsOrderShuffle e) (hπ : (e.permCongr (Perm.sumCongr α β)).descentCount ≤ 1) :
    (∀ x y : Fin (r + 2) ⊕ Fin (s + 2),
      partOneTag (r + 2) (s + 2) t.val m.val x = true →
      partOneTag (r + 2) (s + 2) t.val m.val y = false → e x < e y) ∧
    (∀ x y : Fin (r + 2) ⊕ Fin (s + 2),
      partOneTag (r + 2) (s + 2) t.val m.val x = partOneTag (r + 2) (s + 2) t.val m.val y →
      e x < e y → e (Perm.sumCongr α β x) < e (Perm.sumCongr α β y)) := by
  let N := r + s + 3
  have hN : (r + 2) + (s + 2) = N + 1 := by omega
  let e' : Fin (r + 2) ⊕ Fin (s + 2) ≃ Fin (N + 1) := e.trans (finCongr hN)
  let π' : Perm (Fin (N + 1)) := e'.permCongr (Perm.sumCongr α β)
  have hπ' : π'.descentCount ≤ 1 := by
    have hcongr : π' = (finCongr hN).permCongr (e.permCongr (Perm.sumCongr α β)) := by
      ext z; simp [π', e']
    rw [hcongr, descentCount_permCongr_finCongr]
    exact hπ
  have hπ'_fp : ∀ z : Fin (N + 1), π' z ≠ z := by
    intro z hz
    rcases hy : e'.symm z with i | u
    · have hez : e' (Sum.inl i) = z := by rw [← hy, e'.apply_symm_apply]
      rw [← hez] at hz
      simp only [π', Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inl] at hz
      exact hα_fp i (Sum.inl.inj (e'.injective hz))
    · have hez : e' (Sum.inr u) = z := by rw [← hy, e'.apply_symm_apply]
      rw [← hez] at hz
      simp only [π', Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inr] at hz
      exact hβ_fp u (Sum.inr.inj (e'.injective hz))
  obtain ⟨d, ⟨hd, hd'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne
    hπ' (hπ'_fp 0) (hπ'_fp (Fin.last N))
  have hposN : (0 : Fin (N + 1)) < Fin.last N := Fin.lt_def.mpr (Nat.succ_pos _)
  have hπL := strictMono_le_of_descentCount_le_one hπ' (by rw [hd, hd']; exact hposN)
  have hπR := strictMono_ge_of_descentCount_le_one hπ' (by rw [hd, hd']; exact hposN)
  have h_inl_sep : e' (Sum.inl t.castSucc) ≤ d.castSucc ∧ d.succ ≤ e' (Sum.inl t.succ) := by
    have hlt1 : e' (Sum.inl t.castSucc) < e' (Sum.inl t.succ) :=
      Fin.lt_def.mpr (he.1 t.castSucc_lt_succ)
    have hlt2 : π' (e' (Sum.inl t.succ)) < π' (e' (Sum.inl t.castSucc)) := by
      have heq1 : π' (e' (Sum.inl t.succ)) = e' (Sum.inl 0) := by
        simp [π', Equiv.permCongr_apply, ht']
      have heq2 : π' (e' (Sum.inl t.castSucc)) = e' (Sum.inl (Fin.last (r + 1))) := by
        simp [π', Equiv.permCongr_apply, ht]
      rw [heq1, heq2]
      exact Fin.lt_def.mpr (he.1 (Fin.lt_def.mpr (Nat.succ_pos _)))
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hge : d.succ ≤ e' (Sum.inl t.castSucc) := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hnot)
      exact lt_asymm (hπR hge (hge.trans hlt1.le) hlt1) hlt2
    · by_contra hnot
      have hle : e' (Sum.inl t.succ) ≤ d.castSucc := Fin.le_castSucc_iff.mpr (not_le.mp hnot)
      exact lt_asymm (hπL (hlt1.le.trans hle) hle hlt1) hlt2
  have h_inr_sep : e' (Sum.inr m.castSucc) ≤ d.castSucc ∧ d.succ ≤ e' (Sum.inr m.succ) := by
    have hlt1 : e' (Sum.inr m.castSucc) < e' (Sum.inr m.succ) :=
      Fin.lt_def.mpr (he.2 m.castSucc_lt_succ)
    have hlt2 : π' (e' (Sum.inr m.succ)) < π' (e' (Sum.inr m.castSucc)) := by
      have heq1 : π' (e' (Sum.inr m.succ)) = e' (Sum.inr 0) := by
        simp [π', Equiv.permCongr_apply, hm']
      have heq2 : π' (e' (Sum.inr m.castSucc)) = e' (Sum.inr (Fin.last (s + 1))) := by
        simp [π', Equiv.permCongr_apply, hm]
      rw [heq1, heq2]
      exact Fin.lt_def.mpr (he.2 (Fin.lt_def.mpr (Nat.succ_pos _)))
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hge : d.succ ≤ e' (Sum.inr m.castSucc) := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hnot)
      exact lt_asymm (hπR hge (hge.trans hlt1.le) hlt1) hlt2
    · by_contra hnot
      have hle : e' (Sum.inr m.succ) ≤ d.castSucc := Fin.le_castSucc_iff.mpr (not_le.mp hnot)
      exact lt_asymm (hπL (hlt1.le.trans hle) hle hlt1) hlt2
  have hp1 : ∀ x : Fin (r + 2) ⊕ Fin (s + 2),
      partOneTag (r + 2) (s + 2) t.val m.val x = true → e' x ≤ d.castSucc := by
    rintro (i | u) hx
    · simp only [partOneTag, decide_eq_true_eq] at hx
      exact le_trans (he.1.monotone (Fin.le_def.mpr hx)) h_inl_sep.1
    · simp only [partOneTag, decide_eq_true_eq] at hx
      exact le_trans (he.2.monotone (Fin.le_def.mpr hx)) h_inr_sep.1
  have hp2 : ∀ y : Fin (r + 2) ⊕ Fin (s + 2),
      partOneTag (r + 2) (s + 2) t.val m.val y = false → d.succ ≤ e' y := by
    rintro (i | u) hy
    · simp only [partOneTag, decide_eq_false_iff_not] at hy
      exact le_trans h_inl_sep.2 (he.1.monotone (Fin.le_def.mpr (by dsimp; omega)))
    · simp only [partOneTag, decide_eq_false_iff_not] at hy
      exact le_trans h_inr_sep.2 (he.2.monotone (Fin.le_def.mpr (by dsimp; omega)))
  refine ⟨fun x y hx hy ↦ ?_, fun x y hpart hlt ↦ ?_⟩
  · have hlt' : e' x < e' y :=
      lt_of_le_of_lt (hp1 x hx) (lt_of_lt_of_le d.castSucc_lt_succ (hp2 y hy))
    exact Fin.lt_def.mp hlt'
  · cases hx : partOneTag (r + 2) (s + 2) t.val m.val x
    · have hy : partOneTag (r + 2) (s + 2) t.val m.val y = false := hpart.symm.trans hx
      have hmono := hπR (hp2 x hx) (hp2 y hy) hlt
      have h1 : π' (e' x) = e' (Perm.sumCongr α β x) := by simp [π', Equiv.permCongr_apply]
      have h2 : π' (e' y) = e' (Perm.sumCongr α β y) := by simp [π', Equiv.permCongr_apply]
      rw [h1, h2] at hmono
      exact Fin.lt_def.mpr hmono
    · have hy : partOneTag (r + 2) (s + 2) t.val m.val y = true := hpart.symm.trans hx
      have hmono := hπL (hp1 x hx) (hp1 y hy) hlt
      have h1 : π' (e' x) = e' (Perm.sumCongr α β x) := by simp [π', Equiv.permCongr_apply]
      have h2 : π' (e' y) = e' (Perm.sumCongr α β y) := by simp [π', Equiv.permCongr_apply]
      rw [h1, h2] at hmono
      exact Fin.lt_def.mpr hmono

private lemma cycle_pow_hits {n : ℕ} {σ : Perm (Fin n)} (hcyc : σ.IsCycle)
    (hcard : σ.support.card = n) (x y : Fin n) : ∃ k : ℕ, (σ ^ k) x = y := by
  have hx : σ x ≠ x := apply_ne_self_of_card_support hcard x
  have hy : σ y ≠ y := apply_ne_self_of_card_support hcard y
  exact (hcyc.sameCycle hx hy).exists_nat_pow_eq

private lemma shift_const_of_cycle_and_parts {r s : ℕ}
    {α : Perm (Fin (r + 2))} {β : Perm (Fin (s + 2))}
    (hα_cyc : α.IsCycle) (hα_card : α.support.card = r + 2)
    (t : Fin (r + 1)) (m : Fin (s + 1))
    {e₁ e₂ : Fin (r + 2) ⊕ Fin (s + 2) ≃ Fin ((r + 2) + (s + 2))}
    (he₁ : IsOrderShuffle e₁) (he₂ : IsOrderShuffle e₂)
    (hsep₁ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x = true →
      partOneTag (r + 2) (s + 2) t.val m.val y = false → e₁ x < e₁ y)
    (hsep₂ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x = true →
      partOneTag (r + 2) (s + 2) t.val m.val y = false → e₂ x < e₂ y)
    (hmono₁ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x =
      partOneTag (r + 2) (s + 2) t.val m.val y →
      e₁ x < e₁ y → e₁ (Perm.sumCongr α β x) < e₁ (Perm.sumCongr α β y))
    (hmono₂ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x =
      partOneTag (r + 2) (s + 2) t.val m.val y →
      e₂ x < e₂ y → e₂ (Perm.sumCongr α β x) < e₂ (Perm.sumCongr α β y))
    {j : ℕ} (hj_pos : 1 ≤ j)
    (hj_max : ∀ i : Fin (r + 2), surpassLeft e₂ i ≤ surpassLeft e₁ i + j)
    {i₀ : Fin (r + 2)} (hi₀ : surpassLeft e₂ i₀ = surpassLeft e₁ i₀ + j) :
    ∀ i : Fin (r + 2), surpassLeft e₂ i = surpassLeft e₁ i + j := by
  have hstep : ∀ i : Fin (r + 2), surpassLeft e₂ i = surpassLeft e₁ i + j →
      surpassLeft e₂ (α i) = surpassLeft e₁ (α i) + j := by
    intro i hi_eq
    let S : Finset (Fin (s + 2)) := Finset.univ.filter fun u : Fin (s + 2) ↦
      surpassLeft e₁ i ≤ u.val ∧ u.val < surpassLeft e₁ i + j
    have hS_card : S.card = j := by
      have hle_s : surpassLeft e₁ i + j ≤ s + 2 := by
        have := (val_le_inl_of_isOrderShuffle he₂ i).2
        dsimp [surpassLeft] at hi_eq ⊢; omega
      have hbij : S.card = (Finset.range j).card := by
        refine Finset.card_bij (fun u _ ↦ u.val - surpassLeft e₁ i)
          (fun u hu ↦ Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hu).2; omega))
          (fun u₁ hu₁ u₂ hu₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            omega))
          (fun d hd ↦ ⟨⟨surpassLeft e₁ i + d, by have := Finset.mem_range.mp hd; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := Finset.mem_range.mp hd; dsimp; omega⟩, by dsimp; omega⟩)
      rwa [Finset.card_range] at hbij
    have hmap_sub : S.image β ⊆ Finset.univ.filter fun v : Fin (s + 2) ↦
        surpassLeft e₁ (α i) ≤ v.val ∧ v.val < surpassLeft e₂ (α i) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hu_mem := (Finset.mem_filter.mp hu).2
      have h1 : e₁ (Sum.inl i) < e₁ (Sum.inr u) := by
        by_contra hle
        have hlt := lt_of_le_of_ne (not_lt.mp hle) (fun h ↦ Sum.inr_ne_inl (e₁.injective h))
        have := (inr_lt_inl_iff_lt_surpassLeft he₁ i u).mp hlt
        omega
      have h2 : e₂ (Sum.inr u) < e₂ (Sum.inl i) :=
        (inr_lt_inl_iff_lt_surpassLeft he₂ i u).mpr (by omega)
      have hpart : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl i) =
          partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u) := by
        cases hp1 : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl i) <;>
          cases hp2 : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u)
        · rfl
        · exact absurd (hsep₁ _ _ hp2 hp1) (lt_asymm h1)
        · exact absurd (hsep₂ _ _ hp1 hp2) (lt_asymm h2)
        · rfl
      have h1' := hmono₁ _ _ hpart h1
      have h2' := hmono₂ _ _ hpart.symm h2
      simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr] at h1' h2'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_contra hlt
        have := (inr_lt_inl_iff_lt_surpassLeft he₁ (α i) (β u)).mpr (not_le.mp hlt)
        exact lt_asymm h1' this
      · exact (inr_lt_inl_iff_lt_surpassLeft he₂ (α i) (β u)).mp h2'
    have hcard_le : j ≤ (Finset.univ.filter fun v : Fin (s + 2) ↦
        surpassLeft e₁ (α i) ≤ v.val ∧ v.val < surpassLeft e₂ (α i)).card := by
      calc j = (S.image β).card := by rw [Finset.card_image_of_injective _ β.injective, hS_card]
        _ ≤ _ := Finset.card_le_card hmap_sub
    have hsub_ico : (Finset.univ.filter fun v : Fin (s + 2) ↦
        surpassLeft e₁ (α i) ≤ v.val ∧ v.val < surpassLeft e₂ (α i)).card ≤
        surpassLeft e₂ (α i) - surpassLeft e₁ (α i) := by
      have hbij2 : (Finset.univ.filter fun v : Fin (s + 2) ↦
          surpassLeft e₁ (α i) ≤ v.val ∧ v.val < surpassLeft e₂ (α i)).card ≤
          (Finset.Ico (surpassLeft e₁ (α i)) (surpassLeft e₂ (α i))).card := by
        refine Finset.card_le_card_of_injOn (fun v ↦ v.val)
          (fun v hv ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
      rwa [Nat.card_Ico] at hbij2
    have hmax := hj_max (α i)
    omega
  intro i
  obtain ⟨k, hk⟩ := cycle_pow_hits hα_cyc hα_card i₀ i
  have hpow : ∀ m : ℕ, surpassLeft e₂ ((α ^ m) i₀) = surpassLeft e₁ ((α ^ m) i₀) + j := by
    intro m
    induction m with
    | zero => simpa using hi₀
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hstep _ ih
  rw [← hk]
  exact hpow k

private lemma block_div_mod_of_constant_shifts {r s j j' : ℕ}
    (hj_pos : 1 ≤ j) (hj'_pos : 1 ≤ j')
    {e₁ e₂ : Fin (r + 2) ⊕ Fin (s + 2) ≃ Fin ((r + 2) + (s + 2))}
    (he₁ : IsOrderShuffle e₁) (he₂ : IsOrderShuffle e₂)
    (hv : ∀ i : Fin (r + 2), surpassLeft e₂ i = surpassLeft e₁ i + j)
    (hw : ∀ u : Fin (s + 2), surpassRight e₁ u = surpassRight e₂ u + j') :
    (∀ i : Fin (r + 2), surpassLeft e₁ i = (i.val / j') * j) ∧
    (∀ u : Fin (s + 2), surpassRight e₂ u = (u.val / j) * j') ∧
    j ∣ (s + 2) := by
  have h_lt_j' : ∀ i : Fin (r + 2), i.val < j' → surpassLeft e₁ i = 0 := by
    intro i hi
    by_contra hne
    have h0_lt : (0 : Fin (s + 2)).val < surpassLeft e₁ i := Nat.pos_of_ne_zero hne
    have hle := (lt_surpassLeft_iff_surpassRight_le he₁ i 0).mp h0_lt
    have hw0 := hw 0
    omega
  have h_step_r : ∀ i : Fin (r + 2), (hi : i.val + j' < r + 2) →
      surpassLeft e₁ ⟨i.val + j', hi⟩ = surpassLeft e₁ i + j := by
    intro i hi
    let i' : Fin (r + 2) := ⟨i.val + j', hi⟩
    change surpassLeft e₁ i' = surpassLeft e₁ i + j
    have hs1_i' : surpassLeft e₁ i' = (e₁ (Sum.inl i')).val - i'.val := rfl
    have hs2_i' : surpassLeft e₂ i' = (e₂ (Sum.inl i')).val - i'.val := rfl
    have hs1_i : surpassLeft e₁ i = (e₁ (Sum.inl i)).val - i.val := rfl
    have hs2_i : surpassLeft e₂ i = (e₂ (Sum.inl i)).val - i.val := rfl
    have hi'_val : i'.val = i.val + j' := rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge_i' : i'.val ≤ (e₁ (Sum.inl i')).val := (val_le_inl_of_isOrderShuffle he₁ i').1
      have hlt_s : surpassLeft e₁ i' < s + 2 := by
        have h1 : (e₂ (Sum.inl i')).val ≤ i'.val + (s + 2) :=
          (val_le_inl_of_isOrderShuffle he₂ i').2
        have hvi' := hv i'
        omega
      let u : Fin (s + 2) := ⟨surpassLeft e₁ i', hlt_s⟩
      have hu_val : u.val = surpassLeft e₁ i' := rfl
      have hge_u1 : u.val ≤ (e₁ (Sum.inr u)).val := (val_le_inr_of_isOrderShuffle he₁ u).1
      have hge_u2 : u.val ≤ (e₂ (Sum.inr u)).val := (val_le_inr_of_isOrderShuffle he₂ u).1
      have hr1_u : surpassRight e₁ u = (e₁ (Sum.inr u)).val - u.val := rfl
      have hr2_u : surpassRight e₂ u = (e₂ (Sum.inr u)).val - u.val := rfl
      have hvi := hv i
      have h1 : surpassRight e₂ u ≤ i.val :=
        (lt_surpassLeft_iff_surpassRight_le he₂ i u).mp (by omega)
      have h2 : ¬ surpassRight e₁ u ≤ i'.val :=
        mt (lt_surpassLeft_iff_surpassRight_le he₁ i' u).mpr (by omega)
      have hw_u := hw u
      omega
    · have hge_i : i.val ≤ (e₂ (Sum.inl i)).val := (val_le_inl_of_isOrderShuffle he₂ i).1
      have hvi := hv i
      have hvi' := hv i'
      have hlt_s : surpassLeft e₂ i < s + 2 := by
        have h1 : (e₂ (Sum.inl i')).val ≤ i'.val + (s + 2) :=
          (val_le_inl_of_isOrderShuffle he₂ i').2
        omega
      let u : Fin (s + 2) := ⟨surpassLeft e₂ i, hlt_s⟩
      have hu_val : u.val = surpassLeft e₂ i := rfl
      have hge_u1 : u.val ≤ (e₁ (Sum.inr u)).val := (val_le_inr_of_isOrderShuffle he₁ u).1
      have hge_u2 : u.val ≤ (e₂ (Sum.inr u)).val := (val_le_inr_of_isOrderShuffle he₂ u).1
      have hr1_u : surpassRight e₁ u = (e₁ (Sum.inr u)).val - u.val := rfl
      have hr2_u : surpassRight e₂ u = (e₂ (Sum.inr u)).val - u.val := rfl
      have h1 : surpassRight e₁ u ≤ i'.val :=
        (lt_surpassLeft_iff_surpassRight_le he₁ i' u).mp (by omega)
      have h2 : ¬ surpassRight e₂ u ≤ i.val :=
        mt (lt_surpassLeft_iff_surpassRight_le he₂ i u).mpr (by omega)
      have hw_u := hw u
      omega
  have hv_formula : ∀ (k : ℕ) (hk : k < r + 2), surpassLeft e₁ ⟨k, hk⟩ = (k / j') * j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hlt : k < j'
      · rw [Nat.div_eq_of_lt hlt, zero_mul]
        exact h_lt_j' ⟨k, hk⟩ hlt
      · have hge : j' ≤ k := not_lt.mp hlt
        have hstep := h_step_r ⟨k - j', by omega⟩ (by dsimp; omega)
        have heq : (⟨k - j' + j', by omega⟩ : Fin (r + 2)) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at hstep
        rw [hstep, ih (k - j') (by omega) (by omega), Nat.div_eq_sub_div hj'_pos hge,
          Nat.add_mul, one_mul, Nat.add_comm]
  have h_last_eq : surpassLeft e₂ ⟨r + 1, by omega⟩ = s + 2 := by
    let lastR : Fin (r + 2) := ⟨r + 1, by omega⟩
    change surpassLeft e₂ lastR = s + 2
    have hlast_val : lastR.val = r + 1 := rfl
    have hs2_last : surpassLeft e₂ lastR = (e₂ (Sum.inl lastR)).val - lastR.val := rfl
    have hge_last : lastR.val ≤ (e₂ (Sum.inl lastR)).val :=
      (val_le_inl_of_isOrderShuffle he₂ lastR).1
    have hle : (e₂ (Sum.inl lastR)).val ≤ lastR.val + (s + 2) :=
      (val_le_inl_of_isOrderShuffle he₂ lastR).2
    have hge : s + 2 ≤ surpassLeft e₂ lastR := by
      by_contra hlt_s
      let u : Fin (s + 2) := ⟨surpassLeft e₂ lastR, by omega⟩
      have hu_val : u.val = surpassLeft e₂ lastR := rfl
      have hge_u1 : u.val ≤ (e₁ (Sum.inr u)).val := (val_le_inr_of_isOrderShuffle he₁ u).1
      have hge_u2 : u.val ≤ (e₂ (Sum.inr u)).val := (val_le_inr_of_isOrderShuffle he₂ u).1
      have hr1_u : surpassRight e₁ u = (e₁ (Sum.inr u)).val - u.val := rfl
      have hr2_u : surpassRight e₂ u = (e₂ (Sum.inr u)).val - u.val := rfl
      have hw_u := hw u
      have hle_r1 : (e₁ (Sum.inr u)).val ≤ u.val + (r + 2) :=
        (val_le_inr_of_isOrderShuffle he₁ u).2
      have hle_r2 : (e₂ (Sum.inr u)).val ≤ u.val + (r + 2) :=
        (val_le_inr_of_isOrderShuffle he₂ u).2
      have h1 : ¬ surpassRight e₂ u ≤ lastR.val :=
        mt (lt_surpassLeft_iff_surpassRight_le he₂ lastR u).mpr (by omega)
      omega
    omega
  have hdvd_s : j ∣ s + 2 := by
    have h_last := hv ⟨r + 1, by omega⟩
    rw [h_last_eq, hv_formula (r + 1) (by omega)] at h_last
    refine ⟨(r + 1) / j' + 1, ?_⟩
    rw [Nat.mul_add, mul_one, Nat.mul_comm j]
    omega
  have hw_formula : ∀ u : Fin (s + 2), surpassRight e₂ u = (u.val / j) * j' := by
    intro u
    have h_iff : ∀ k : ℕ, (hk : k < r + 2) → (surpassRight e₂ u ≤ k ↔ (u.val / j) * j' ≤ k) := by
      intro k hk
      rw [← lt_surpassLeft_iff_surpassRight_le he₂ ⟨k, hk⟩ u, hv ⟨k, hk⟩, hv_formula k hk]
      have hk_div_lt : (k / j') * j' ≤ k := Nat.div_mul_le_self k j'
      constructor
      · intro hlt
        have hlt_mul : u.val < (k / j' + 1) * j := by rw [Nat.add_mul, one_mul]; omega
        have hdiv_lt : u.val / j < k / j' + 1 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_mul)
        have hdiv_le : u.val / j ≤ k / j' := Nat.lt_succ_iff.mp hdiv_lt
        calc (u.val / j) * j' ≤ (k / j') * j' := Nat.mul_le_mul_right j' hdiv_le
          _ ≤ k := hk_div_lt
      · intro hle
        have hdiv_le : u.val / j ≤ k / j' := (Nat.le_div_iff_mul_le hj'_pos).mpr hle
        have hlt_mul : (u.val / j) * j + j ≤ (k / j' + 1) * j := by
          rw [Nat.add_mul, one_mul]
          have := Nat.mul_le_mul_right j hdiv_le
          omega
        have hmod := Nat.div_add_mod u.val j
        have hmod_lt := Nat.mod_lt u.val hj_pos
        rw [Nat.mul_comm] at hmod
        rw [Nat.add_mul, one_mul] at hlt_mul
        omega
    have hw_le : surpassRight e₂ u ≤ r + 2 := by
      have := (val_le_inr_of_isOrderShuffle he₂ u).2; dsimp [surpassRight]; omega
    have hu_le : (u.val / j) * j' ≤ r + 2 := by
      have h_last := hv ⟨r + 1, by omega⟩
      rw [h_last_eq, hv_formula (r + 1) (by omega)] at h_last
      have hudiv : u.val / j ≤ (r + 1) / j' := by
        have hlt_u : u.val < ((r + 1) / j' + 1) * j := by
          rw [Nat.add_mul, one_mul]; omega
        have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_u)
        omega
      calc (u.val / j) * j' ≤ ((r + 1) / j') * j' := Nat.mul_le_mul_right j' hudiv
        _ ≤ r + 1 := Nat.div_mul_le_self (r + 1) j'
        _ ≤ r + 2 := Nat.le_succ _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (h_iff (surpassRight e₂ u) (by omega)).mp le_rfl
      omega
    · have h1 := (h_iff ((u.val / j) * j') (by omega)).mpr le_rfl
      omega
  exact ⟨fun i ↦ hv_formula i.val i.isLt, hw_formula, hdvd_s⟩

private lemma block_size_eq_one_of_cycle {r j' : ℕ} (hj'_pos : 1 ≤ j') (hdvd : j' ∣ r + 2)
    {α : Perm (Fin (r + 2))} (hα_cyc : α.IsCycle) (hα_card : α.support.card = r + 2)
    (hblock : ∀ i : Fin (r + 2), (α i).val / j' = (α ⟨(i.val / j') * j',
      lt_of_le_of_lt (Nat.div_mul_le_self i.val j') i.isLt⟩).val / j')
    (hmono_block : ∀ ⦃i₁ i₂ : Fin (r + 2)⦄, i₁.val / j' = i₂.val / j' → i₁ < i₂ → α i₁ < α i₂) :
    j' = 1 := by
  have hmod : ∀ i : Fin (r + 2), (α i).val % j' = i.val % j' := by
    intro i
    let a := i.val / j'
    have ha_lt : a * j' + j' ≤ r + 2 := by
      rcases hdvd with ⟨q, hq⟩
      have haq : a < q := Nat.div_lt_of_lt_mul (by omega)
      have hmul := Nat.mul_le_mul_right j' (show a + 1 ≤ q by omega)
      rw [Nat.add_mul, one_mul, Nat.mul_comm q j', ← hq] at hmul
      exact hmul
    obtain ⟨aj, haj⟩ : ∃ aj, aj = a * j' := ⟨a * j', rfl⟩
    have ha_lt' : aj + j' ≤ r + 2 := haj ▸ ha_lt
    have ha_lt0 : aj < r + 2 := by omega
    let p₀ : Fin (r + 2) := ⟨aj, ha_lt0⟩
    let p_top : Fin (r + 2) :=
      ⟨aj + (j' - 1), Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) aj) ha_lt'⟩
    have hdiv_block : ∀ (ℓ : ℕ) (hℓ : ℓ < j'),
        (aj + ℓ) / j' = a := by
      intro ℓ hℓ
      rw [haj, Nat.add_comm, Nat.add_mul_div_right _ _ hj'_pos,
        Nat.div_eq_of_lt hℓ, zero_add]
    have hlower : ∀ (ℓ : ℕ) (hℓ : ℓ < j'),
        (α p₀).val + ℓ ≤
          (α ⟨aj + ℓ, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hℓ aj) ha_lt'⟩).val := by
      intro ℓ hℓ
      induction ℓ with
      | zero => simp [p₀]
      | succ ℓ ih =>
        let p_cur : Fin (r + 2) :=
          ⟨aj + ℓ, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) aj) ha_lt'⟩
        let p_nxt : Fin (r + 2) :=
          ⟨aj + (ℓ + 1), Nat.lt_of_lt_of_le (Nat.add_lt_add_left hℓ aj) ha_lt'⟩
        have hstep_lt : α p_cur < α p_nxt :=
          hmono_block (by dsimp [p_cur, p_nxt]; rw [hdiv_block ℓ (by omega), hdiv_block (ℓ + 1) hℓ])
            (Fin.lt_def.mpr (by dsimp [p_cur, p_nxt]; omega))
        have h1 := ih (by omega)
        have h2 : (α p_cur).val < (α p_nxt).val := hstep_lt
        dsimp only [p_cur, p_nxt] at h2
        omega
    have hupper_rev : ∀ (m : ℕ) (hm : m < j'),
        (α ⟨aj + (j' - 1 - m),
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) aj) ha_lt'⟩).val + m ≤
          (α p_top).val := by
      intro m hm
      induction m with
      | zero =>
        have hfin : (⟨aj + (j' - 1 - 0),
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) aj) ha_lt'⟩ : Fin (r + 2)) =
            p_top := Fin.ext (by dsimp [p_top])
        rw [hfin, add_zero]
      | succ m ih =>
        let p_lo : Fin (r + 2) :=
          ⟨aj + (j' - 1 - (m + 1)),
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) aj) ha_lt'⟩
        let p_hi : Fin (r + 2) :=
          ⟨aj + (j' - 1 - m),
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) aj) ha_lt'⟩
        have hstep_lt : α p_lo < α p_hi :=
          hmono_block (by
            dsimp [p_lo, p_hi]
            rw [hdiv_block (j' - 1 - (m + 1)) (by omega), hdiv_block (j' - 1 - m) (by omega)])
            (Fin.lt_def.mpr (by dsimp [p_lo, p_hi]; omega))
        have h1 := ih (by omega)
        have h2 : (α p_lo).val < (α p_hi).val := hstep_lt
        dsimp only [p_lo, p_hi] at h2
        omega
    have htop_div : (α p_top).val / j' = (α p₀).val / j' := by
      have hb := hblock p_top
      have hfin : (⟨p_top.val / j' * j',
          lt_of_le_of_lt (Nat.div_mul_le_self p_top.val j') p_top.isLt⟩ : Fin (r + 2)) = p₀ :=
        Fin.ext (by dsimp [p₀, p_top]; rw [hdiv_block (j' - 1) (by omega), haj])
      rw [hfin] at hb
      exact hb
    have hrem_p0 : ((α p₀).val / j') * j' + (α p₀).val % j' = (α p₀).val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hrem_top : ((α p₀).val / j') * j' + (α p_top).val % j' = (α p_top).val := by
      rw [← htop_div, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hmod_top_lt := Nat.mod_lt (α p_top).val hj'_pos
    have hrem_i : a * j' + i.val % j' = i.val := by
      have := Nat.div_add_mod i.val j'
      rw [Nat.mul_comm] at this
      exact this
    have hlt_mod : i.val % j' < j' := Nat.mod_lt i.val hj'_pos
    have hfin_i : (⟨aj + i.val % j', by omega⟩ : Fin (r + 2)) = i := Fin.ext (by dsimp; omega)
    have hlo := hlower (i.val % j') hlt_mod
    have hhi := hupper_rev (j' - 1 - i.val % j') (by omega)
    have hfin_i' : (⟨aj + (j' - 1 - (j' - 1 - i.val % j')),
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) aj) ha_lt'⟩ : Fin (r + 2)) = i :=
      Fin.ext (by dsimp; omega)
    rw [hfin_i] at hlo
    rw [hfin_i'] at hhi
    have hval_i : (α i).val = ((α p₀).val / j') * j' + i.val % j' := by omega
    rw [hval_i, Nat.mul_comm _ j', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
  have hpow_mod : ∀ k : ℕ, ((α ^ k) 0).val % j' = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, hmod, ih]
  obtain ⟨k, hk⟩ := cycle_pow_hits hα_cyc hα_card 0 ⟨1, by omega⟩
  have h1 := hpow_mod k
  rw [hk] at h1
  dsimp only at h1
  by_contra hne1
  have hge2 : 2 ≤ j' := by omega
  rw [Nat.mod_eq_of_lt hge2] at h1
  omega

private lemma swap_of_constant_shifts {r s j j' : ℕ} (hj_pos : 1 ≤ j) (hj'_pos : 1 ≤ j')
    {α : Perm (Fin (r + 2))} {β : Perm (Fin (s + 2))}
    (hα_cyc : α.IsCycle) (hα_card : α.support.card = r + 2)
    (hβ_cyc : β.IsCycle) (hβ_card : β.support.card = s + 2)
    (t : Fin (r + 1)) (m : Fin (s + 1))
    {f₁ f₂ : Fin (r + 2) ⊕ Fin (s + 2) ≃ Fin ((r + 2) + (s + 2))}
    (hf₁ : IsOrderShuffle f₁) (hf₂ : IsOrderShuffle f₂)
    (hs₁ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x = true →
      partOneTag (r + 2) (s + 2) t.val m.val y = false → f₁ x < f₁ y)
    (hs₂ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x = true →
      partOneTag (r + 2) (s + 2) t.val m.val y = false → f₂ x < f₂ y)
    (hm₁ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x =
      partOneTag (r + 2) (s + 2) t.val m.val y →
      f₁ x < f₁ y → f₁ (Perm.sumCongr α β x) < f₁ (Perm.sumCongr α β y))
    (hm₂ : ∀ x y, partOneTag (r + 2) (s + 2) t.val m.val x =
      partOneTag (r + 2) (s + 2) t.val m.val y →
      f₂ x < f₂ y → f₂ (Perm.sumCongr α β x) < f₂ (Perm.sumCongr α β y))
    (hv : ∀ i : Fin (r + 2), surpassLeft f₂ i = surpassLeft f₁ i + j)
    (hw : ∀ u : Fin (s + 2), surpassRight f₁ u = surpassRight f₂ u + j') :
    ∃ h : r + 2 = s + 2, h ▸ α = β ∧
      ∀ x : Fin (r + 2) ⊕ Fin (s + 2),
        f₂ x = f₁ (Equiv.sumCongr (finCongr h.symm) (finCongr h) (Equiv.sumComm _ _ x)) := by
  obtain ⟨hv1, hw2, hdvd_s⟩ :=
    block_div_mod_of_constant_shifts hj_pos hj'_pos hf₁ hf₂ hv hw
  have hswap_group_iff : ∀ (w : Fin (r + 2)) (u : Fin (s + 2)),
      (f₁ (Sum.inl w) < f₁ (Sum.inr u) ∧ f₂ (Sum.inr u) < f₂ (Sum.inl w)) ↔
      w.val / j' = u.val / j := by
    intro w u
    have h_f1 : f₁ (Sum.inl w) < f₁ (Sum.inr u) ↔ (w.val / j') * j ≤ u.val := by
      rw [← hv1 w]
      constructor
      · intro hlt
        by_contra hnot
        have := (inr_lt_inl_iff_lt_surpassLeft hf₁ w u).mpr (not_le.mp hnot)
        exact lt_asymm hlt this
      · intro hle
        by_contra hnot
        have hlt' := lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦ Sum.inr_ne_inl (f₁.injective h))
        have := (inr_lt_inl_iff_lt_surpassLeft hf₁ w u).mp hlt'
        omega
    have h_f2 : f₂ (Sum.inr u) < f₂ (Sum.inl w) ↔ u.val < (w.val / j') * j + j := by
      rw [inr_lt_inl_iff_lt_surpassLeft hf₂ w u, hv w, hv1 w]
    rw [h_f1, h_f2]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : w.val / j' ≤ u.val / j := (Nat.le_div_iff_mul_le hj_pos).mpr hlo
      have hlt_mul : u.val < (w.val / j' + 1) * j := by rw [Nat.add_mul, one_mul]; omega
      have h2 : u.val / j ≤ w.val / j' :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_mul))
      exact le_antisymm h1 h2
    · intro heq
      refine ⟨?_, ?_⟩
      · calc (w.val / j') * j = (u.val / j) * j := by rw [heq]
          _ ≤ u.val := Nat.div_mul_le_self u.val j
      · calc u.val = (u.val / j) * j + u.val % j := by
              rw [Nat.mul_comm]; exact (Nat.div_add_mod u.val j).symm
          _ < (u.val / j) * j + j := Nat.add_lt_add_left (Nat.mod_lt u.val hj_pos) _
          _ = (w.val / j') * j + j := by rw [heq]
  have hblock_α : ∀ i : Fin (r + 2),
      (α i).val / j' = (α ⟨(i.val / j') * j',
        lt_of_le_of_lt (Nat.div_mul_le_self i.val j') i.isLt⟩).val / j' := by
    intro i
    let i₀ : Fin (r + 2) := ⟨(i.val / j') * j',
      lt_of_le_of_lt (Nat.div_mul_le_self i.val j') i.isLt⟩
    have hi₀_div : i₀.val / j' = i.val / j' := by
      dsimp [i₀]; exact Nat.mul_div_left _ hj'_pos
    have hu_lt : (i.val / j') * j < s + 2 := by
      have h_last := hv ⟨r + 1, by omega⟩
      have hle_s := (val_le_inl_of_isOrderShuffle hf₂ ⟨r + 1, by omega⟩).2
      rw [hv1 ⟨r + 1, by omega⟩] at h_last
      dsimp [surpassLeft] at h_last hle_s
      have hdiv_le : i.val / j' ≤ (r + 1) / j' := Nat.div_le_div_right (by omega)
      have hmul := Nat.mul_le_mul_right j hdiv_le
      omega
    let u : Fin (s + 2) := ⟨(i.val / j') * j, hu_lt⟩
    have hu_div : u.val / j = i.val / j' := by
      dsimp [u]; exact Nat.mul_div_left _ hj_pos
    have hmap_group : ∀ w : Fin (r + 2), w.val / j' = u.val / j →
        (α w).val / j' = (β u).val / j := by
      intro w hw_eq
      obtain ⟨h1, h2⟩ := (hswap_group_iff w u).mpr hw_eq
      have hpart : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl w) =
          partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u) := by
        cases hp1 : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl w) <;>
          cases hp2 : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u)
        · rfl
        · exact absurd (hs₁ _ _ hp2 hp1) (lt_asymm h1)
        · exact absurd (hs₂ _ _ hp1 hp2) (lt_asymm h2)
        · rfl
      have h1' := hm₁ _ _ hpart h1
      have h2' := hm₂ _ _ hpart.symm h2
      simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr] at h1' h2'
      exact (hswap_group_iff (α w) (β u)).mp ⟨h1', h2'⟩
    exact (hmap_group i hu_div.symm).trans (hmap_group i₀ (hi₀_div.trans hu_div.symm)).symm
  have hdvd_r : j' ∣ r + 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hmod
    have hrem_pos : 1 ≤ (r + 2) % j' := Nat.pos_of_ne_zero hmod
    have hrem_lt : (r + 2) % j' < j' := Nat.mod_lt (r + 2) hj'_pos
    let b_last := (r + 2) / j'
    have hdiv_mod_r := Nat.div_add_mod (r + 2) j'
    rw [Nat.mul_comm] at hdiv_mod_r
    let fib (b : ℕ) : Finset (Fin (r + 2)) :=
      Finset.univ.filter fun i : Fin (r + 2) ↦ i.val / j' = b
    have hfib_full : ∀ b < b_last, (fib b).card = j' := by
      intro b hb
      have hbij : (fib b).card = (Finset.range j').card := by
        refine Finset.card_bij (fun i _ ↦ i.val % j')
          (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i.val hj'_pos))
          (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hm1 := Nat.div_add_mod i₁.val j'
            have hm2 := Nat.div_add_mod i₂.val j'
            rw [h1] at hm1; rw [h2] at hm2
            omega))
          (fun ℓ hℓ ↦ by
            have hℓ_lt := Finset.mem_range.mp hℓ
            have hb_lt : b * j' + ℓ < r + 2 := by
              have hmul := Nat.mul_le_mul_right j' (show b + 1 ≤ b_last by omega)
              rw [Nat.add_mul, one_mul] at hmul
              dsimp [b_last] at *; omega
            refine ⟨⟨b * j' + ℓ, hb_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hj'_pos,
                Nat.div_eq_of_lt hℓ_lt, zero_add]
            · dsimp only
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ_lt])
      rwa [Finset.card_range] at hbij
    have hfib_last : (fib b_last).card = (r + 2) % j' := by
      have hbij : (fib b_last).card = (Finset.range ((r + 2) % j')).card := by
        refine Finset.card_bij (fun i _ ↦ i.val % j')
          (fun i hi ↦ Finset.mem_range.mpr (by
            have h1 := (Finset.mem_filter.mp hi).2
            have hm1 := Nat.div_add_mod i.val j'
            dsimp [b_last] at h1
            rw [h1, Nat.mul_comm] at hm1
            have := i.isLt
            omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hm1 := Nat.div_add_mod i₁.val j'
            have hm2 := Nat.div_add_mod i₂.val j'
            rw [h1] at hm1; rw [h2] at hm2
            omega))
          (fun ℓ hℓ ↦ by
            have hℓ_lt := Finset.mem_range.mp hℓ
            refine ⟨⟨b_last * j' + ℓ, by dsimp [b_last] at *; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hj'_pos,
                Nat.div_eq_of_lt (by omega), zero_add]
            · dsimp only
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      rwa [Finset.card_range] at hbij
    have hfib_inv : ∀ i ∈ fib b_last, α i ∈ fib b_last := by
      intro i hi
      let b' := (α i).val / j'
      have hb'_le : b' ≤ b_last := Nat.div_le_div_right (by have := (α i).isLt; omega)
      have hmap_sub : ∀ y ∈ fib b_last, α⁻¹ y ∈ fib b_last := by
        intro y hy
        let x := α⁻¹ y
        let bx := x.val / j'
        have hbx_le : bx ≤ b_last := Nat.div_le_div_right (by have := x.isLt; omega)
        by_contra hne_bx
        have hbx_ne : bx ≠ b_last := fun h ↦
          hne_bx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hbx_lt : bx < b_last := lt_of_le_of_ne hbx_le hbx_ne
        have hsub : (fib bx).image α ⊆ fib b_last := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          have hw_div := (Finset.mem_filter.mp hw).2
          have hx_div : x.val / j' = bx := rfl
          have hblk_w := hblock_α w
          have hblk_x := hblock_α x
          have hsame_blk : (⟨w.val / j' * j',
              lt_of_le_of_lt (Nat.div_mul_le_self w.val j') w.isLt⟩ : Fin (r + 2)) =
              ⟨x.val / j' * j',
              lt_of_le_of_lt (Nat.div_mul_le_self x.val j') x.isLt⟩ :=
            Fin.ext (by dsimp only; rw [hw_div, hx_div])
          rw [hsame_blk] at hblk_w
          have hax : α x = y := α.apply_symm_apply y
          rw [hax] at hblk_x
          have hy_div := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk_w.trans (hblk_x.symm.trans hy_div)⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ α.injective, hfib_full bx hbx_lt, hfib_last] at hcard
        omega
      have hpre_eq : (fib b_last).image (⇑α⁻¹) = fib b_last :=
        Finset.eq_of_subset_of_card_le
          (fun z hz ↦ by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            exact hmap_sub y hy)
          (by rw [Finset.card_image_of_injective _ α⁻¹.injective])
      have hi_pre : i ∈ (fib b_last).image (⇑α⁻¹) := hpre_eq.symm ▸ hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi_pre
      have hay : α (α⁻¹ y) = y := α.apply_symm_apply y
      rwa [hay]
    have hlast_mem : (⟨r + 1, by omega⟩ : Fin (r + 2)) ∈ fib b_last := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [b_last]
      have hrem_eq : r + 1 = ((r + 2) / j') * j' + ((r + 2) % j' - 1) := by omega
      rw [hrem_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hj'_pos,
        Nat.div_eq_of_lt (by omega), zero_add]
    have hpow_mem : ∀ k : ℕ, (α ^ k) ⟨r + 1, by omega⟩ ∈ fib b_last := by
      intro k
      induction k with
      | zero => simpa using hlast_mem
      | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hfib_inv _ ih
    obtain ⟨k, hk⟩ := cycle_pow_hits hα_cyc hα_card ⟨r + 1, by omega⟩ 0
    have h0_mem := hpow_mem k
    rw [hk] at h0_mem
    have hb0 : b_last = 0 := by
      simpa [b_last] using (Finset.mem_filter.mp h0_mem).2.symm
    dsimp [b_last] at hb0
    rw [hb0, zero_mul, zero_add] at hdiv_mod_r
    have hv1_0 := hv1 0
    rw [Fin.val_zero, Nat.zero_div, zero_mul] at hv1_0
    have hv_0 := hv 0
    rw [hv1_0, zero_add] at hv_0
    have hw2_0 := hw2 0
    rw [Fin.val_zero, Nat.zero_div, zero_mul] at hw2_0
    have hw_0 := hw 0
    rw [hw2_0, zero_add] at hw_0
    have hle_r := (val_le_inr_of_isOrderShuffle hf₁ 0).2
    dsimp [surpassRight] at hw_0 hle_r
    omega
  have hmono_block_α : ∀ ⦃i₁ i₂ : Fin (r + 2)⦄,
      i₁.val / j' = i₂.val / j' → i₁ < i₂ → α i₁ < α i₂ := by
    intro i₁ i₂ hdiv hlt
    have hpart : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl i₁) =
        partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl i₂) := by
      by_contra hne_p
      have h1 : i₁.val ≤ t.val ∧ t.val < i₂.val := by
        simp only [partOneTag, decide_eq_decide] at hne_p
        have := Fin.lt_def.mp hlt; omega
      have hd1 : i₁.val / j' ≤ t.castSucc.val / j' := Nat.div_le_div_right h1.1
      have hd2 : t.succ.val / j' ≤ i₂.val / j' := Nat.div_le_div_right h1.2
      have hdiv_t : t.castSucc.val / j' = t.succ.val / j' := by
        have := Nat.div_le_div_right (c := j') (show t.castSucc.val ≤ t.succ.val by dsimp; omega)
        omega
      have hlt_m : f₁ (Sum.inr ⟨m.val, by omega⟩) < f₁ (Sum.inl t.succ) :=
        hs₁ _ _ (by simp [partOneTag]) (by simp [partOneTag])
      have hm_le := (inr_lt_inl_iff_lt_surpassLeft hf₁ t.succ ⟨m.val, by omega⟩).mp hlt_m
      have hv1_t := hv1 t.castSucc
      have hv1_ts := hv1 t.succ
      rw [← hdiv_t] at hv1_ts
      have hv_t := hv t.castSucc
      have hsep_t := (val_le_inl_of_isOrderShuffle hf₂ t.castSucc).2
      dsimp [surpassLeft] at hm_le hv1_t hv1_ts hv_t hsep_t
      let u : Fin (s + 2) := ⟨m.val + 1, by omega⟩
      have hu_lt : f₂ (Sum.inr u) < f₂ (Sum.inl t.castSucc) :=
        (inr_lt_inl_iff_lt_surpassLeft hf₂ t.castSucc u).mpr (by dsimp [u, surpassLeft]; omega)
      have hu_gt : f₂ (Sum.inl t.castSucc) < f₂ (Sum.inr u) :=
        hs₂ _ _ (by simp [partOneTag]) (by simp [partOneTag, u])
      exact lt_asymm hu_lt hu_gt
    have hlt_f₁ : f₁ (Sum.inl i₁) < f₁ (Sum.inl i₂) := hf₁.1 hlt
    have hres := hm₁ _ _ hpart hlt_f₁
    simp only [Perm.sumCongr_apply, Sum.map_inl] at hres
    exact (hf₁.1.lt_iff_lt).mp hres
  have hj'_eq_one : j' = 1 :=
    block_size_eq_one_of_cycle hj'_pos hdvd_r hα_cyc hα_card hblock_α hmono_block_α
  subst hj'_eq_one
  have hblock_β : ∀ u : Fin (s + 2),
      (β u).val / j = (β ⟨(u.val / j) * j,
        lt_of_le_of_lt (Nat.div_mul_le_self u.val j) u.isLt⟩).val / j := by
    intro u
    let u₀ : Fin (s + 2) := ⟨(u.val / j) * j,
      lt_of_le_of_lt (Nat.div_mul_le_self u.val j) u.isLt⟩
    have hu₀_div : u₀.val / j = u.val / j := by
      dsimp [u₀]; exact Nat.mul_div_left _ hj_pos
    have hw_lt : u.val / j < r + 2 := by
      let lastS : Fin (s + 2) := ⟨s + 1, by omega⟩
      have h_last := hw lastS
      have hle_r := (val_le_inr_of_isOrderShuffle hf₁ lastS).2
      rw [hw2 lastS] at h_last
      have hdiv_le : u.val / j ≤ lastS.val / j := Nat.div_le_div_right (by dsimp [lastS]; omega)
      have hmul_le : (u.val / j) * j ≤ (lastS.val / j) * j := Nat.mul_le_mul_right j hdiv_le
      have hle1 : u.val / j ≤ (u.val / j) * j := Nat.le_mul_of_pos_right _ hj_pos
      dsimp [surpassRight] at h_last hle_r
      omega
    let w : Fin (r + 2) := ⟨u.val / j, hw_lt⟩
    have hw_div : w.val / 1 = u.val / j := Nat.div_one _
    have hmap_group : ∀ u' : Fin (s + 2), w.val / 1 = u'.val / j →
        (α w).val / 1 = (β u').val / j := by
      intro u' hu'_eq
      obtain ⟨h1, h2⟩ := (hswap_group_iff w u').mpr hu'_eq
      have hpart : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl w) =
          partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u') := by
        cases hp1 : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inl w) <;>
          cases hp2 : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u')
        · rfl
        · exact absurd (hs₁ _ _ hp2 hp1) (lt_asymm h1)
        · exact absurd (hs₂ _ _ hp1 hp2) (lt_asymm h2)
        · rfl
      have h1' := hm₁ _ _ hpart h1
      have h2' := hm₂ _ _ hpart.symm h2
      simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr] at h1' h2'
      exact (hswap_group_iff (α w) (β u')).mp ⟨h1', h2'⟩
    exact (hmap_group u hw_div).symm.trans (hmap_group u₀ (hw_div.trans hu₀_div.symm))
  have hmono_block_β : ∀ ⦃u₁ u₂ : Fin (s + 2)⦄,
      u₁.val / j = u₂.val / j → u₁ < u₂ → β u₁ < β u₂ := by
    intro u₁ u₂ hdiv hlt
    have hpart : partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u₁) =
        partOneTag (r + 2) (s + 2) t.val m.val (Sum.inr u₂) := by
      by_contra hne_p
      have h1 : u₁.val ≤ m.val ∧ m.val < u₂.val := by
        simp only [partOneTag, decide_eq_decide] at hne_p
        have := Fin.lt_def.mp hlt; omega
      have hd1 : u₁.val / j ≤ m.castSucc.val / j := Nat.div_le_div_right h1.1
      have hd2 : m.succ.val / j ≤ u₂.val / j := Nat.div_le_div_right h1.2
      have hdiv_m : m.castSucc.val / j = m.succ.val / j := by
        have := Nat.div_le_div_right (c := j) (show m.castSucc.val ≤ m.succ.val by dsimp; omega)
        omega
      have hlt_t : f₂ (Sum.inl t.castSucc) < f₂ (Sum.inr m.succ) :=
        hs₂ _ _ (by simp [partOneTag]) (by simp [partOneTag])
      have ht_lt_surp := (inl_lt_inr_iff_lt_surpassRight hf₂ t.castSucc m.succ).mp hlt_t
      have hw2_m := hw2 m.castSucc
      have hw2_ms := hw2 m.succ
      rw [← hdiv_m] at hw2_ms
      have hw_m := hw m.castSucc
      have hw_ms := hw m.succ
      have ht_lt : t.val < r + 1 := t.isLt
      let w : Fin (r + 2) := ⟨t.val + 1, by omega⟩
      have hw_lt : f₁ (Sum.inr m.castSucc) < f₁ (Sum.inl w) :=
        hs₁ _ _ (by simp [partOneTag]) (by simp [partOneTag, w])
      have hw_gt := (inr_lt_inl_iff_lt_surpassLeft hf₁ w m.castSucc).mp hw_lt
      have hw_le := (lt_surpassLeft_iff_surpassRight_le hf₁ w m.castSucc).mp hw_gt
      dsimp [surpassRight, w] at ht_lt_surp hw2_m hw2_ms hw_m hw_ms hw_le
      omega
    have hlt_f₂ : f₂ (Sum.inr u₁) < f₂ (Sum.inr u₂) := hf₂.2 hlt
    have hres := hm₂ _ _ hpart hlt_f₂
    simp only [Perm.sumCongr_apply, Sum.map_inr] at hres
    exact (hf₂.2.lt_iff_lt).mp hres
  have hj_eq_one : j = 1 :=
    block_size_eq_one_of_cycle hj_pos hdvd_s hβ_cyc hβ_card hblock_β hmono_block_β
  subst hj_eq_one
  have h_last_eq : surpassLeft f₂ ⟨r + 1, by omega⟩ = s + 2 := by
    let lastR : Fin (r + 2) := ⟨r + 1, by omega⟩
    change surpassLeft f₂ lastR = s + 2
    have hge_last := (val_le_inl_of_isOrderShuffle hf₂ lastR).1
    have hle := (val_le_inl_of_isOrderShuffle hf₂ lastR).2
    have hlast_val : lastR.val = r + 1 := rfl
    have hsl2 : surpassLeft f₂ lastR = (f₂ (Sum.inl lastR)).val - lastR.val := rfl
    have hge : s + 2 ≤ surpassLeft f₂ lastR := by
      by_contra hlt_s
      let u : Fin (s + 2) := ⟨surpassLeft f₂ lastR, by omega⟩
      have hu_val : u.val = surpassLeft f₂ lastR := rfl
      have hu_sub : u.val = (f₂ (Sum.inl lastR)).val - lastR.val := rfl
      have hnot_lt : ¬ f₂ (Sum.inr u) < f₂ (Sum.inl lastR) := by
        rw [inr_lt_inl_iff_lt_surpassLeft hf₂]; omega
      have hlt_iu : f₂ (Sum.inl lastR) < f₂ (Sum.inr u) :=
        lt_of_le_of_ne (not_lt.mp hnot_lt) (fun h ↦ Sum.inl_ne_inr (f₂.injective h))
      have hlt_val : (f₂ (Sum.inl lastR)).val < (f₂ (Sum.inr u)).val :=
        Fin.lt_def.mp hlt_iu
      have hw_u := hw u
      have hle_r := (val_le_inr_of_isOrderShuffle hf₁ u).2
      have hr1 : surpassRight f₁ u = (f₁ (Sum.inr u)).val - u.val := rfl
      have hr2 : surpassRight f₂ u = (f₂ (Sum.inr u)).val - u.val := rfl
      omega
    omega
  have hrs : r + 2 = s + 2 := by
    have h_last := hv ⟨r + 1, by omega⟩
    rw [h_last_eq, hv1 ⟨r + 1, by omega⟩, Nat.div_one, mul_one] at h_last
    dsimp only at h_last
    omega
  have hrs' : r = s := by omega
  subst hrs'
  have hf₁_inl : ∀ i : Fin (r + 2), (f₁ (Sum.inl i)).val = 2 * i.val := fun i ↦ by
    have h1 := hv1 i; rw [Nat.div_one, mul_one] at h1
    have hle := (val_le_inl_of_isOrderShuffle hf₁ i).1
    dsimp [surpassLeft] at h1; omega
  have hf₂_inl : ∀ i : Fin (r + 2), (f₂ (Sum.inl i)).val = 2 * i.val + 1 := fun i ↦ by
    have h1 := hv i
    have h2 := hv1 i; rw [Nat.div_one, mul_one] at h2
    have hle := (val_le_inl_of_isOrderShuffle hf₂ i).1
    dsimp [surpassLeft] at h1 h2; omega
  have hf₁_inr : ∀ u : Fin (r + 2), (f₁ (Sum.inr u)).val = 2 * u.val + 1 := fun u ↦ by
    have h1 := hw2 u; rw [Nat.div_one, mul_one] at h1
    have h2 := hw u
    have hle := (val_le_inr_of_isOrderShuffle hf₁ u).1
    dsimp [surpassRight] at h1 h2; omega
  have hf₂_inr : ∀ u : Fin (r + 2), (f₂ (Sum.inr u)).val = 2 * u.val := fun u ↦ by
    have h1 := hw2 u; rw [Nat.div_one, mul_one] at h1
    have hle := (val_le_inr_of_isOrderShuffle hf₂ u).1
    dsimp [surpassRight] at h1; omega
  have he_swap : ∀ x : Fin (r + 2) ⊕ Fin (r + 2),
      f₂ x = f₁ (Equiv.sumCongr (finCongr rfl) (finCongr rfl) (Equiv.sumComm _ _ x)) := by
    rintro (i | u) <;> ext <;> simp [hf₁_inl, hf₂_inl, hf₁_inr, hf₂_inr]
  have hαβ : α = β := by
    ext i
    have hlt1 : f₁ (Sum.inl i) < f₁ (Sum.inr i) := by
      rw [Fin.lt_def, hf₁_inl, hf₁_inr]; omega
    have hlt2 : f₂ (Sum.inr i) < f₂ (Sum.inl i) := by
      rw [Fin.lt_def, hf₂_inr, hf₂_inl]; omega
    have hpart : partOneTag (r + 2) (r + 2) t.val m.val (Sum.inl i) =
        partOneTag (r + 2) (r + 2) t.val m.val (Sum.inr i) := by
      cases hp1 : partOneTag (r + 2) (r + 2) t.val m.val (Sum.inl i) <;>
        cases hp2 : partOneTag (r + 2) (r + 2) t.val m.val (Sum.inr i)
      · rfl
      · exact absurd (hs₁ _ _ hp2 hp1) (lt_asymm hlt1)
      · exact absurd (hs₂ _ _ hp1 hp2) (lt_asymm hlt2)
      · rfl
    have h1' := hm₁ _ _ hpart hlt1
    have h2' := hm₂ _ _ hpart.symm hlt2
    simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, Fin.lt_def,
      hf₁_inl, hf₁_inr, hf₂_inl, hf₂_inr] at h1' h2'
    omega
  exact ⟨rfl, hαβ, he_swap⟩

/-- **Lemma (`\label{lem:determined_order}`, general dichotomy)**: if $\alpha \in \mathfrak{S}_r$
and $\beta \in \mathfrak{S}_s$ are Grassmannian cycles of length $\ge 2$ (`IsCycle`, full support,
`descentCount ≤ 1`) and $e_1, e_2 : \mathrm{Fin}\ r \oplus \mathrm{Fin}\ s \simeq
\mathrm{Fin}\ (r + s)$ are order-preserving shuffles producing Grassmannian compositions of
$(\alpha, \beta)$, then either $e_1 = e_2$ or ($r = s$, $\alpha \cong \beta$, and $e_2$ swaps the
two summands of $e_1$). In either case,
$e_1.\mathrm{permCongr}(\alpha \oplus \beta) = e_2.\mathrm{permCongr}(\alpha \oplus \beta)$. -/
theorem determined_order_same_or_swap {r s : ℕ} (α : Perm (Fin r)) (β : Perm (Fin s))
    (hα_cyc : α.IsCycle) (hα_card : α.support.card = r) (hα_des : α.descentCount ≤ 1)
    (hβ_cyc : β.IsCycle) (hβ_card : β.support.card = s) (hβ_des : β.descentCount ≤ 1)
    (e₁ e₂ : Fin r ⊕ Fin s ≃ Fin (r + s))
    (he₁ : IsOrderShuffle e₁) (he₂ : IsOrderShuffle e₂)
    (hπ₁ : (e₁.permCongr (Perm.sumCongr α β)).descentCount ≤ 1)
    (hπ₂ : (e₂.permCongr (Perm.sumCongr α β)).descentCount ≤ 1) :
    (e₁ = e₂ ∨ ∃ h : r = s, h ▸ α = β ∧
      ∀ x : Fin r ⊕ Fin s,
        e₂ x = e₁ (Equiv.sumCongr (finCongr h.symm) (finCongr h) (Equiv.sumComm _ _ x))) ∧
      e₁.permCongr (Perm.sumCongr α β) = e₂.permCongr (Perm.sumCongr α β) := by
  have hr2 : 2 ≤ r := two_le_of_isCycle_of_card_support hα_cyc hα_card
  have hs2 : 2 ≤ s := two_le_of_isCycle_of_card_support hβ_cyc hβ_card
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  have hα_fp : ∀ x, α x ≠ x := apply_ne_self_of_card_support hα_card
  have hβ_fp : ∀ y, β y ≠ y := apply_ne_self_of_card_support hβ_card
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne
    hα_des (hα_fp 0) (hα_fp (Fin.last (r' + 1)))
  obtain ⟨m, ⟨hm, hm'⟩, _⟩ := existsUnique_descent_of_grassmannian_ne
    hβ_des (hβ_fp 0) (hβ_fp (Fin.last (s' + 1)))
  obtain ⟨hsep₁, hmono₁⟩ := determined_order_parts_and_mono hα_fp hβ_fp ht ht' hm hm' he₁ hπ₁
  obtain ⟨hsep₂, hmono₂⟩ := determined_order_parts_and_mono hα_fp hβ_fp ht ht' hm hm' he₂ hπ₂
  by_cases heq : e₁ = e₂
  · subst heq; exact ⟨Or.inl rfl, rfl⟩
  · suffices hswap : ∃ h : r' + 2 = s' + 2, h ▸ α = β ∧
        ∀ x : Fin (r' + 2) ⊕ Fin (s' + 2),
          e₂ x = e₁ (Equiv.sumCongr (finCongr h.symm) (finCongr h) (Equiv.sumComm _ _ x)) by
      refine ⟨Or.inr hswap, ?_⟩
      obtain ⟨h_rs, hαβ, hcomm⟩ := hswap
      have hrs : r' = s' := by omega
      subst hrs
      simp only at hαβ hcomm
      subst hαβ
      ext z
      simp only [Equiv.permCongr_apply]
      have heq_symm : e₂.symm z = Equiv.sumComm (Fin (r' + 2)) (Fin (r' + 2)) (e₁.symm z) := by
        apply e₂.injective
        rw [e₂.apply_symm_apply, hcomm]
        simp
      rw [heq_symm, hcomm]
      rcases e₁.symm z with i | u <;> simp
    have hnot_all : ¬ ∀ i : Fin (r' + 2), surpassLeft e₁ i = surpassLeft e₂ i :=
      fun hall ↦ heq (eq_of_surpassLeft_eq he₁ he₂ hall)
    push Not at hnot_all
    have h_shift_both : ∀ (f₁ f₂ : Fin (r' + 2) ⊕ Fin (s' + 2) ≃ Fin ((r' + 2) + (s' + 2))),
        IsOrderShuffle f₁ → IsOrderShuffle f₂ →
        (∀ x y, partOneTag (r' + 2) (s' + 2) t.val m.val x = true →
          partOneTag (r' + 2) (s' + 2) t.val m.val y = false → f₁ x < f₁ y) →
        (∀ x y, partOneTag (r' + 2) (s' + 2) t.val m.val x = true →
          partOneTag (r' + 2) (s' + 2) t.val m.val y = false → f₂ x < f₂ y) →
        (∀ x y, partOneTag (r' + 2) (s' + 2) t.val m.val x =
          partOneTag (r' + 2) (s' + 2) t.val m.val y →
          f₁ x < f₁ y → f₁ (Perm.sumCongr α β x) < f₁ (Perm.sumCongr α β y)) →
        (∀ x y, partOneTag (r' + 2) (s' + 2) t.val m.val x =
          partOneTag (r' + 2) (s' + 2) t.val m.val y →
          f₂ x < f₂ y → f₂ (Perm.sumCongr α β x) < f₂ (Perm.sumCongr α β y)) →
        (∃ i₀ : Fin (r' + 2), surpassLeft f₁ i₀ < surpassLeft f₂ i₀) →
        ∃ (j j' : ℕ), 1 ≤ j ∧ 1 ≤ j' ∧
          (∀ i : Fin (r' + 2), surpassLeft f₂ i = surpassLeft f₁ i + j) ∧
          (∀ u : Fin (s' + 2), surpassRight f₁ u = surpassRight f₂ u + j') := by
      intro f₁ f₂ hf₁ hf₂ hs₁ hs₂ hm₁ hm₂ ⟨i₀, hi₀⟩
      let diffs : Finset ℕ := Finset.univ.image fun i : Fin (r' + 2) ↦
        surpassLeft f₂ i - surpassLeft f₁ i
      have hdiffs_ne : diffs.Nonempty := ⟨_, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
      let j := diffs.max' hdiffs_ne
      obtain ⟨i_max, _, hj_eq⟩ := Finset.mem_image.mp (Finset.max'_mem diffs hdiffs_ne)
      have hj_pos : 1 ≤ j := by
        have hle := Finset.le_max' diffs (surpassLeft f₂ i₀ - surpassLeft f₁ i₀)
          (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩)
        omega
      have hj_max : ∀ i : Fin (r' + 2), surpassLeft f₂ i ≤ surpassLeft f₁ i + j := by
        intro i
        have hle := Finset.le_max' diffs (surpassLeft f₂ i - surpassLeft f₁ i)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        omega
      have hi_max_eq : surpassLeft f₂ i_max = surpassLeft f₁ i_max + j := by omega
      have hconst_l := shift_const_of_cycle_and_parts hα_cyc hα_card t m hf₁ hf₂ hs₁ hs₂ hm₁ hm₂
        hj_pos hj_max hi_max_eq
      have hw_ex : ∃ u_ex : Fin (s' + 2), surpassRight f₂ u_ex < surpassRight f₁ u_ex := by
        have hlt_s : surpassLeft f₁ 0 < s' + 2 := by
          have := (val_le_inl_of_isOrderShuffle hf₂ 0).2
          have := hconst_l 0; dsimp [surpassLeft] at *; omega
        let u_ex : Fin (s' + 2) := ⟨surpassLeft f₁ 0, hlt_s⟩
        have h1 : surpassRight f₂ u_ex ≤ 0 :=
          (lt_surpassLeft_iff_surpassRight_le hf₂ 0 u_ex).mp (by
            have := hconst_l 0; dsimp [u_ex]; omega)
        have h2 : ¬ surpassRight f₁ u_ex ≤ 0 := by
          change ¬ surpassRight f₁ u_ex ≤ (0 : Fin (r' + 2)).val
          rw [← lt_surpassLeft_iff_surpassRight_le hf₁ 0 u_ex]; dsimp [u_ex]; omega
        exact ⟨u_ex, by omega⟩
      obtain ⟨u_ex, hu_ex⟩ := hw_ex
      let rdiffs : Finset ℕ := Finset.univ.image fun u : Fin (s' + 2) ↦
        surpassRight f₁ u - surpassRight f₂ u
      have hrdiffs_ne : rdiffs.Nonempty := ⟨_, Finset.mem_image.mpr ⟨u_ex, Finset.mem_univ _, rfl⟩⟩
      let j' := rdiffs.max' hrdiffs_ne
      obtain ⟨u_max, _, hj'_eq⟩ := Finset.mem_image.mp (Finset.max'_mem rdiffs hrdiffs_ne)
      have hj'_pos : 1 ≤ j' := by
        have hle := Finset.le_max' rdiffs (surpassRight f₁ u_ex - surpassRight f₂ u_ex)
          (Finset.mem_image.mpr ⟨u_ex, Finset.mem_univ _, rfl⟩)
        omega
      have hj'_max : ∀ u : Fin (s' + 2), surpassRight f₁ u ≤ surpassRight f₂ u + j' := by
        intro u
        have hle := Finset.le_max' rdiffs (surpassRight f₁ u - surpassRight f₂ u)
          (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
        omega
      have hu_max_eq : surpassRight f₁ u_max = surpassRight f₂ u_max + j' := by omega
      let swapE (f : Fin (r' + 2) ⊕ Fin (s' + 2) ≃ Fin ((r' + 2) + (s' + 2))) :
          Fin (s' + 2) ⊕ Fin (r' + 2) ≃ Fin ((s' + 2) + (r' + 2)) :=
        (Equiv.sumComm (Fin (s' + 2)) (Fin (r' + 2))).trans
          (f.trans (finCongr (Nat.add_comm (r' + 2) (s' + 2))))
      have hconst_r : ∀ u : Fin (s' + 2), surpassRight f₁ u = surpassRight f₂ u + j' := by
        have hsw := shift_const_of_cycle_and_parts hβ_cyc hβ_card m t
          (e₁ := swapE f₂) (e₂ := swapE f₁) ⟨hf₂.2, hf₂.1⟩ ⟨hf₁.2, hf₁.1⟩
          (fun x y hx hy ↦ Fin.lt_def.mpr (hs₂ _ _
            (by rcases x with u | i <;> exact hx) (by rcases y with u | i <;> exact hy)))
          (fun x y hx hy ↦ Fin.lt_def.mpr (hs₁ _ _
            (by rcases x with u | i <;> exact hx) (by rcases y with u | i <;> exact hy)))
          (fun x y hp hlt ↦ by
            have hp' : partOneTag (r' + 2) (s' + 2) t.val m.val (Equiv.sumComm _ _ x) =
                partOneTag (r' + 2) (s' + 2) t.val m.val (Equiv.sumComm _ _ y) := by
              rcases x with u | i <;> rcases y with u' | i' <;> exact hp
            have hres := hm₂ _ _ hp' hlt
            rcases x with u | i <;> rcases y with u' | i' <;> exact Fin.lt_def.mpr hres)
          (fun x y hp hlt ↦ by
            have hp' : partOneTag (r' + 2) (s' + 2) t.val m.val (Equiv.sumComm _ _ x) =
                partOneTag (r' + 2) (s' + 2) t.val m.val (Equiv.sumComm _ _ y) := by
              rcases x with u | i <;> rcases y with u' | i' <;> exact hp
            have hres := hm₁ _ _ hp' hlt
            rcases x with u | i <;> rcases y with u' | i' <;> exact Fin.lt_def.mpr hres)
          hj'_pos
          (fun u ↦ hj'_max u)
          hu_max_eq
        intro u
        exact hsw u
      exact ⟨j, j', hj_pos, hj'_pos, hconst_l, hconst_r⟩
    obtain ⟨i₀, hi₀⟩ := hnot_all
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · obtain ⟨j, j', hj_pos, hj'_pos, hv, hw⟩ :=
        h_shift_both e₁ e₂ he₁ he₂ hsep₁ hsep₂ hmono₁ hmono₂ ⟨i₀, hlt⟩
      exact swap_of_constant_shifts hj_pos hj'_pos hα_cyc hα_card hβ_cyc hβ_card t m
        he₁ he₂ hsep₁ hsep₂ hmono₁ hmono₂ hv hw
    · obtain ⟨j, j', hj_pos, hj'_pos, hv, hw⟩ :=
        h_shift_both e₂ e₁ he₂ he₁ hsep₂ hsep₁ hmono₂ hmono₁ ⟨i₀, hgt⟩
      obtain ⟨h_rs, hαβ, hswap12⟩ :=
        swap_of_constant_shifts hj_pos hj'_pos hα_cyc hα_card hβ_cyc hβ_card t m
          he₂ he₁ hsep₂ hsep₁ hmono₂ hmono₁ hv hw
      refine ⟨h_rs, hαβ, fun x ↦ ?_⟩
      have hrs : r' = s' := by omega
      subst hrs
      have h := hswap12 (Equiv.sumComm (Fin (r' + 2)) (Fin (r' + 2)) x)
      simpa using h.symm

/-- **Lemma (`\label{lem:determined_order}`)**: given distinct Grassmannian cycles
$\alpha \in \mathfrak{S}_r$ and $\beta \in \mathfrak{S}_s$ of length $\ge 2$, there is at most
one Grassmannian composition of $\alpha$ and $\beta$. -/
theorem determined_order {r s : ℕ} (α : Perm (Fin r)) (β : Perm (Fin s))
    (hα_cyc : α.IsCycle) (hα_card : α.support.card = r) (hα_des : α.descentCount ≤ 1)
    (hβ_cyc : β.IsCycle) (hβ_card : β.support.card = s) (hβ_des : β.descentCount ≤ 1)
    (hne : r ≠ s ∨ ∃ h : r = s, h ▸ α ≠ β)
    (e₁ e₂ : Fin r ⊕ Fin s ≃ Fin (r + s))
    (he₁ : IsOrderShuffle e₁) (he₂ : IsOrderShuffle e₂)
    (hπ₁ : (e₁.permCongr (Perm.sumCongr α β)).descentCount ≤ 1)
    (hπ₂ : (e₂.permCongr (Perm.sumCongr α β)).descentCount ≤ 1) :
    e₁ = e₂ ∧ e₁.permCongr (Perm.sumCongr α β) = e₂.permCongr (Perm.sumCongr α β) := by
  obtain ⟨hdisj, hperm⟩ := determined_order_same_or_swap α β hα_cyc hα_card hα_des
    hβ_cyc hβ_card hβ_des e₁ e₂ he₁ he₂ hπ₁ hπ₂
  refine ⟨?_, hperm⟩
  rcases hdisj with rfl | ⟨hrs, hαβ, _⟩
  · rfl
  · exfalso
    rcases hne with hne_rs | ⟨hrs', hne_αβ⟩
    · exact hne_rs hrs
    · subst hrs
      exact hne_αβ hαβ

/-! ### Concrete $j = 1, j' = 2$ non-cycle example (`arXiv:2408.01211v1`, lines 470–473) -/

attribute [local instance] Equiv.Perm.instDecidableIsCycle

/-- Concrete example from Section 3.2 (`arXiv:2408.01211v1`, lines 470–473): with $j = 1$ and
$j' = 2$ on $\mathfrak{S}_6 \oplus \mathfrak{S}_3$, the two order-preserving shuffles
corresponding to
$3 \prec_1 4 \prec_1 \overline{2} \prec_1 5 \prec_1 6 \prec_1 \overline{3} \prec_1 1 \prec_1 2
\prec_1 \overline{1}$ and
$\overline{2} \prec_2 3 \prec_2 4 \prec_2 \overline{3} \prec_2 5 \prec_2 6 \prec_2 \overline{1}
\prec_2 1 \prec_2 2$
produce distinct shuffles ($e_1 \neq e_2$) that both yield Grassmannian compositions of
$\alpha = 345612 \in \mathfrak{S}_6$ and $\beta = 231 \in \mathfrak{S}_3$, forcing $\alpha$ to
preserve $\{0, 2, 4\}$ and $\{1, 3, 5\}$ and hence not be a $6$-cycle (`¬ α.IsCycle`). -/
theorem example_noncycle_block_swap :
    let α : Perm (Fin 6) := finRotate 6 ^ 2
    let β : Perm (Fin 3) := finRotate 3
    let e₁ : Fin 6 ⊕ Fin 3 ≃ Fin 9 :=
      { toFun := Sum.elim ![0, 1, 3, 4, 6, 7] ![2, 5, 8]
        invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2,
          Sum.inl 3, Sum.inr 1, Sum.inl 4, Sum.inl 5, Sum.inr 2]
        left_inv := by decide
        right_inv := by decide }
    let e₂ : Fin 6 ⊕ Fin 3 ≃ Fin 9 :=
      { toFun := Sum.elim ![1, 2, 4, 5, 7, 8] ![0, 3, 6]
        invFun := ![Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1,
          Sum.inl 2, Sum.inl 3, Sum.inr 2, Sum.inl 4, Sum.inl 5]
        left_inv := by decide
        right_inv := by decide }
    IsOrderShuffle e₁ ∧ IsOrderShuffle e₂ ∧ e₁ ≠ e₂ ∧
      (e₁.permCongr (Perm.sumCongr α β)).descentCount = 1 ∧
      (e₂.permCongr (Perm.sumCongr α β)).descentCount = 1 ∧
      ¬ α.IsCycle := by
  dsimp only
  refine ⟨⟨Fin.strictMono_iff_lt_succ.mpr (by decide),
      Fin.strictMono_iff_lt_succ.mpr (by decide)⟩,
    ⟨Fin.strictMono_iff_lt_succ.mpr (by decide),
      Fin.strictMono_iff_lt_succ.mpr (by decide)⟩,
    by decide, ?_, ?_, by decide⟩
  · rw [Perm.descentCount_succ_eq_card_filter]; decide
  · rw [Perm.descentCount_succ_eq_card_filter]; decide

end Papers.arxiv_2408_01211
