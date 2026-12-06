module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21129.CombLattices

/-!
# Down-Set Bijection Between the Comb Lattices $L$ and $M$

Formalization of the explicit bijection `α : combLatticeL ≃ combLatticeM` matching isomorphic
down-sets `Set.Iic a ≃o Set.Iic (α a)` from Section 2.6 of Robert Paré,
*Taut functors and the difference operator* (`arXiv:2407.21129`,
`Section2.tex`, lines 1743–1764).

## Main declarations

- `exists_bij_downset_combLatticeL_combLatticeM`

## Source correspondence

- `Section2.tex` (lines 1743–1764):
  `exists_bij_downset_combLatticeL_combLatticeM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

section CombDownsets

private noncomputable def rescale (a b c d x : ℝ) : ℝ :=
  if a = b then c else c + (x - a) * (d - c) / (b - a)

private lemma rescale_mem_Icc {a b c d x : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hiff : a = b ↔ c = d) (hx : x ∈ Set.Icc a b) : rescale a b c d x ∈ Set.Icc c d := by
  by_cases heq : a = b
  · simp only [rescale, ite_eq_left heq, Set.mem_Icc]; exact ⟨le_rfl, (hiff.mp heq).symm ▸ le_rfl⟩
  · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    have hdc : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd fun h ↦ heq (hiff.mpr h))
    simp only [rescale, ite_eq_right heq, Set.mem_Icc]
    have hx1 : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hnonneg : 0 ≤ (x - a) * (d - c) / (b - a) := by positivity
    have hdiv : (x - a) * (d - c) / (b - a) ≤ d - c := by
      rw [div_le_iff₀ hba]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hdc.le).trans_eq (mul_comm _ _)
    exact ⟨by linarith, by linarith⟩

private lemma rescale_mem_Ioc {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Set.Ioc a b) : rescale a b c d x ∈ Set.Ioc c d := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  simp only [rescale, ite_eq_right hab.ne, Set.mem_Ioc]
  have hx1 : 0 < x - a := sub_pos.mpr hx.1
  have hpos : 0 < (x - a) * (d - c) / (b - a) := by positivity
  have hdiv : (x - a) * (d - c) / (b - a) ≤ d - c := by
    rw [div_le_iff₀ hba]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hdc.le).trans_eq (mul_comm _ _)
  exact ⟨by linarith, by linarith⟩

private lemma rescale_comp_inv {a b c d x : ℝ} (hiff : a = b ↔ c = d) (hx : x ∈ Set.Icc a b) :
    rescale c d a b (rescale a b c d x) = x := by
  by_cases heq : a = b
  · simp only [rescale, ite_eq_left heq, ite_eq_left (hiff.mp heq)]; linarith [hx.1, hx.2, heq]
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    have hdc : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm fun h ↦ heq (hiff.mpr h))
    simp only [rescale, ite_eq_right heq, ite_eq_right fun h ↦ heq (hiff.mpr h)]
    field_simp; ring

private lemma rescale_mono {a b c d x y : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hxy : x ≤ y) : rescale a b c d x ≤ rescale a b c d y := by
  by_cases heq : a = b
  · simp [rescale, ite_eq_left heq]
  · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
    simp only [rescale, ite_eq_right heq]; gcongr

private noncomputable def iccOrderIsoOfIcc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hiff : a = b ↔ c = d) : Set.Icc a b ≃o Set.Icc c d :=
  OrderIso.ofHomInv
    ⟨fun x ↦ ⟨rescale a b c d x.1, rescale_mem_Icc hab hcd hiff x.2⟩,
      fun _ _ hxy ↦ rescale_mono hab hcd hxy⟩
    ⟨fun y ↦ ⟨rescale c d a b y.1, rescale_mem_Icc hcd hab hiff.symm y.2⟩,
      fun _ _ hxy ↦ rescale_mono hcd hab hxy⟩
    (by ext y; exact rescale_comp_inv hiff.symm y.2)
    (by ext x; exact rescale_comp_inv hiff x.2)

private lemma iccChain_disjoint {l r : ℕ → ℝ} (hlr : ∀ k, l k ≤ r k)
    (hdec : ∀ k, r (k + 1) < l k) {j k : ℕ} (hjk : j < k) : r k < l j := by
  induction k, hjk using Nat.le_induction with
  | base => exact hdec j
  | succ m _ ih => exact lt_trans (hdec m) (lt_of_le_of_lt (hlr m) ih)

private lemma iccChain_unique {l r : ℕ → ℝ} (hlr : ∀ k, l k ≤ r k)
    (hdec : ∀ k, r (k + 1) < l k) {j k : ℕ} {x : ℝ}
    (hj : x ∈ Set.Icc (l j) (r j)) (hk : x ∈ Set.Icc (l k) (r k)) : j = k := by
  rcases lt_trichotomy j k with h | rfl | h
  · have := iccChain_disjoint hlr hdec h; linarith [hj.1, hk.2]
  · rfl
  · have := iccChain_disjoint hlr hdec h; linarith [hk.1, hj.2]

private noncomputable def iccChainToFun (l r l' r' : ℕ → ℝ)
    (hlr : ∀ k, l k ≤ r k) (hlr' : ∀ k, l' k ≤ r' k) (hdeg : ∀ k, l k = r k ↔ l' k = r' k)
    (x : ({0} ∪ ⋃ k : ℕ, Set.Icc (l k) (r k) : Set ℝ)) :
    ({0} ∪ ⋃ k : ℕ, Set.Icc (l' k) (r' k) : Set ℝ) :=
  if hx0 : (x : ℝ) = 0 then ⟨0, Or.inl rfl⟩
  else
    let hxU := Set.mem_iUnion.mp (x.2.resolve_left hx0)
    let k := Classical.choose hxU
    ⟨rescale (l k) (r k) (l' k) (r' k) (x : ℝ),
      Or.inr (Set.mem_iUnion.mpr ⟨k,
        rescale_mem_Icc (hlr k) (hlr' k) (hdeg k) (Classical.choose_spec hxU)⟩)⟩

private lemma iccChainToFun_zero (l r l' r' : ℕ → ℝ)
    (hlr : ∀ k, l k ≤ r k) (hlr' : ∀ k, l' k ≤ r' k) (hdeg : ∀ k, l k = r k ↔ l' k = r' k)
    {x : ({0} ∪ ⋃ k : ℕ, Set.Icc (l k) (r k) : Set ℝ)} (hx0 : (x : ℝ) = 0) :
    (iccChainToFun l r l' r' hlr hlr' hdeg x : ℝ) = 0 := by
  simp [iccChainToFun, hx0]

private lemma iccChainToFun_mem (l r l' r' : ℕ → ℝ)
    (hlr : ∀ k, l k ≤ r k) (hl_pos : ∀ k, 0 < l k) (hdec : ∀ k, r (k + 1) < l k)
    (hlr' : ∀ k, l' k ≤ r' k) (hdeg : ∀ k, l k = r k ↔ l' k = r' k)
    {x : ({0} ∪ ⋃ k : ℕ, Set.Icc (l k) (r k) : Set ℝ)} {k : ℕ}
    (hxk : (x : ℝ) ∈ Set.Icc (l k) (r k)) :
    (iccChainToFun l r l' r' hlr hlr' hdeg x : ℝ) = rescale (l k) (r k) (l' k) (r' k) (x : ℝ) := by
  have hx0 : (x : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (hl_pos k) hxk.1)
  have hkeq : Classical.choose (Set.mem_iUnion.mp (x.2.resolve_left hx0)) = k :=
    iccChain_unique hlr hdec (Classical.choose_spec (Set.mem_iUnion.mp (x.2.resolve_left hx0))) hxk
  unfold iccChainToFun; rw [dite_eq_right hx0]; dsimp only; rw [hkeq]

private lemma iccChainToFun_mono (l r l' r' : ℕ → ℝ)
    (hlr : ∀ k, l k ≤ r k) (hl_pos : ∀ k, 0 < l k) (hdec : ∀ k, r (k + 1) < l k)
    (hlr' : ∀ k, l' k ≤ r' k) (hl'_pos : ∀ k, 0 < l' k) (hdec' : ∀ k, r' (k + 1) < l' k)
    (hdeg : ∀ k, l k = r k ↔ l' k = r' k) :
    Monotone (iccChainToFun l r l' r' hlr hlr' hdeg) := by
  intro x₁ x₂ hle
  by_cases hx1 : (x₁ : ℝ) = 0
  · change (iccChainToFun l r l' r' hlr hlr' hdeg x₁ : ℝ) ≤ _
    rw [iccChainToFun_zero l r l' r' hlr hlr' hdeg hx1]
    by_cases hx2 : (x₂ : ℝ) = 0
    · rw [iccChainToFun_zero l r l' r' hlr hlr' hdeg hx2]
    · obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp (x₂.2.resolve_left hx2)
      rw [iccChainToFun_mem l r l' r' hlr hl_pos hdec hlr' hdeg hk₂]
      exact (hl'_pos k₂).le.trans (rescale_mem_Icc (hlr k₂) (hlr' k₂) (hdeg k₂) hk₂).1
  · have hx2 : (x₂ : ℝ) ≠ 0 := by
      obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (x₁.2.resolve_left hx1)
      exact ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le (hl_pos k₁) hk₁.1) hle)
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (x₁.2.resolve_left hx1)
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp (x₂.2.resolve_left hx2)
    change (iccChainToFun l r l' r' hlr hlr' hdeg x₁ : ℝ) ≤ _
    rw [iccChainToFun_mem l r l' r' hlr hl_pos hdec hlr' hdeg hk₁,
      iccChainToFun_mem l r l' r' hlr hl_pos hdec hlr' hdeg hk₂]
    rcases lt_trichotomy k₂ k₁ with hlt | heq | hgt
    · exact (rescale_mem_Icc (hlr k₁) (hlr' k₁) (hdeg k₁) hk₁).2.trans
        (le_trans (iccChain_disjoint hlr' hdec' hlt).le
          (rescale_mem_Icc (hlr k₂) (hlr' k₂) (hdeg k₂) hk₂).1)
    · rw [heq]; exact rescale_mono (hlr k₁) (hlr' k₁) hle
    · have hlt' : (x₂ : ℝ) < (x₁ : ℝ) :=
        hk₂.2.trans_lt ((iccChain_disjoint hlr hdec hgt).trans_le hk₁.1)
      exact absurd hle (not_le_of_gt hlt')

private lemma iccChainToFun_comp (l r l' r' : ℕ → ℝ)
    (hlr : ∀ k, l k ≤ r k) (hl_pos : ∀ k, 0 < l k) (hdec : ∀ k, r (k + 1) < l k)
    (hlr' : ∀ k, l' k ≤ r' k) (hl'_pos : ∀ k, 0 < l' k) (hdec' : ∀ k, r' (k + 1) < l' k)
    (hdeg : ∀ k, l k = r k ↔ l' k = r' k) :
    (iccChainToFun l r l' r' hlr hlr' hdeg) ∘
      (iccChainToFun l' r' l r hlr' hlr (fun k ↦ (hdeg k).symm)) = id := by
  ext y
  dsimp only [Function.comp_apply, id_eq]
  by_cases hy0 : (y : ℝ) = 0
  · exact (iccChainToFun_zero l r l' r' hlr hlr' hdeg
      (iccChainToFun_zero l' r' l r hlr' hlr (fun k ↦ (hdeg k).symm) hy0)).trans hy0.symm
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (y.2.resolve_left hy0)
    have h1 := iccChainToFun_mem l' r' l r hlr' hl'_pos hdec' hlr (fun k ↦ (hdeg k).symm) hk
    have hm := rescale_mem_Icc (hlr' k) (hlr k) (hdeg k).symm hk
    rw [← h1] at hm
    change (iccChainToFun l r l' r' hlr hlr' hdeg
      (iccChainToFun l' r' l r hlr' hlr (fun k ↦ (hdeg k).symm) y) : ℝ) = (y : ℝ)
    rw [iccChainToFun_mem l r l' r' hlr hl_pos hdec hlr' hdeg hm, h1]
    exact rescale_comp_inv (hdeg k).symm hk

private noncomputable def iccChainOrderIso {l r l' r' : ℕ → ℝ}
    (hlr : ∀ k, l k ≤ r k) (hl_pos : ∀ k, 0 < l k) (hdec : ∀ k, r (k + 1) < l k)
    (hlr' : ∀ k, l' k ≤ r' k) (hl'_pos : ∀ k, 0 < l' k) (hdec' : ∀ k, r' (k + 1) < l' k)
    (hdeg : ∀ k, l k = r k ↔ l' k = r' k) :
    ({0} ∪ ⋃ k : ℕ, Set.Icc (l k) (r k) : Set ℝ) ≃o
      ({0} ∪ ⋃ k : ℕ, Set.Icc (l' k) (r' k) : Set ℝ) :=
  OrderIso.ofHomInv
    ⟨iccChainToFun l r l' r' hlr hlr' hdeg,
      iccChainToFun_mono l r l' r' hlr hl_pos hdec hlr' hl'_pos hdec' hdeg⟩
    ⟨iccChainToFun l' r' l r hlr' hlr (fun k ↦ (hdeg k).symm),
      iccChainToFun_mono l' r' l r hlr' hl'_pos hdec' hlr hl_pos hdec (fun k ↦ (hdeg k).symm)⟩
    (OrderHom.ext _ _ (iccChainToFun_comp l r l' r' hlr hl_pos hdec hlr' hl'_pos hdec' hdeg))
    (OrderHom.ext _ _ (iccChainToFun_comp l' r' l r hlr' hl'_pos hdec' hlr hl_pos hdec
      (fun k ↦ (hdeg k).symm)))

private def setIicOrderIso {s : Set ℝ} (a : s) :
    Set.Iic a ≃o ({x : ℝ | x ∈ s ∧ x ≤ (a : ℝ)} : Set ℝ) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def unionSplitOrderIso {A₁ A₂ B₁ B₂ : Set ℝ}
    (hA : ∀ x ∈ A₁, ∀ y ∈ A₂, x < y) (hB : ∀ x ∈ B₁, ∀ y ∈ B₂, x < y)
    (e₁ : A₁ ≃o B₁) (e₂ : A₂ ≃o B₂) :
    ((A₁ ∪ A₂ : Set ℝ)) ≃o ((B₁ ∪ B₂ : Set ℝ)) := by
  classical
  let f : ((A₁ ∪ A₂ : Set ℝ)) → ((B₁ ∪ B₂ : Set ℝ)) := fun x ↦
    if hx : (x : ℝ) ∈ A₁ then ⟨(e₁ ⟨x, hx⟩ : ℝ), Or.inl (e₁ ⟨x, hx⟩).2⟩
    else ⟨(e₂ ⟨x, x.2.resolve_left hx⟩ : ℝ), Or.inr (e₂ ⟨x, _⟩).2⟩
  let g : ((B₁ ∪ B₂ : Set ℝ)) → ((A₁ ∪ A₂ : Set ℝ)) := fun y ↦
    if hy : (y : ℝ) ∈ B₁ then ⟨(e₁.symm ⟨y, hy⟩ : ℝ), Or.inl (e₁.symm ⟨y, hy⟩).2⟩
    else ⟨(e₂.symm ⟨y, y.2.resolve_left hy⟩ : ℝ), Or.inr (e₂.symm ⟨y, _⟩).2⟩
  have hfl : ∀ (x : ↑(A₁ ∪ A₂)) (hx : (x : ℝ) ∈ A₁), (f x : ℝ) = (e₁ ⟨x, hx⟩ : ℝ) :=
    fun x hx ↦ by simp [f, dite_eq_left hx]
  have hfr : ∀ (x : ↑(A₁ ∪ A₂)) (hx : (x : ℝ) ∉ A₁),
      (f x : ℝ) = (e₂ ⟨x, x.2.resolve_left hx⟩ : ℝ) :=
    fun x hx ↦ by simp [f, dite_eq_right hx]
  have hgl : ∀ (y : ↑(B₁ ∪ B₂)) (hy : (y : ℝ) ∈ B₁), (g y : ℝ) = (e₁.symm ⟨y, hy⟩ : ℝ) :=
    fun y hy ↦ by simp [g, dite_eq_left hy]
  have hgr : ∀ (y : ↑(B₁ ∪ B₂)) (hy : (y : ℝ) ∉ B₁),
      (g y : ℝ) = (e₂.symm ⟨y, y.2.resolve_left hy⟩ : ℝ) :=
    fun y hy ↦ by simp [g, dite_eq_right hy]
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro x; apply Subtype.ext; by_cases hx : (x : ℝ) ∈ A₁
    · have hy : (f x : ℝ) ∈ B₁ := (hfl x hx).symm ▸ (e₁ ⟨x, hx⟩).2
      rw [hgl (f x) hy, show (⟨(f x : ℝ), hy⟩ : B₁) = e₁ ⟨x, hx⟩ from Subtype.ext (hfl x hx),
        e₁.symm_apply_apply]
    · have hy : (f x : ℝ) ∉ B₁ := fun hm ↦ lt_irrefl _ (hB _ hm _
        ((hfr x hx).symm ▸ (e₂ ⟨x, x.2.resolve_left hx⟩).2))
      rw [hgr (f x) hy, show (⟨(f x : ℝ), (f x).2.resolve_left hy⟩ : B₂) =
        e₂ ⟨x, x.2.resolve_left hx⟩ from Subtype.ext (hfr x hx), e₂.symm_apply_apply]
  · intro y; apply Subtype.ext; by_cases hy : (y : ℝ) ∈ B₁
    · have hx : (g y : ℝ) ∈ A₁ := (hgl y hy).symm ▸ (e₁.symm ⟨y, hy⟩).2
      rw [hfl (g y) hx, show (⟨(g y : ℝ), hx⟩ : A₁) = e₁.symm ⟨y, hy⟩ from Subtype.ext (hgl y hy),
        e₁.apply_symm_apply]
    · have hx : (g y : ℝ) ∉ A₁ := fun hm ↦ lt_irrefl _ (hA _ hm _
        ((hgr y hy).symm ▸ (e₂.symm ⟨y, y.2.resolve_left hy⟩).2))
      rw [hfr (g y) hx, show (⟨(g y : ℝ), (g y).2.resolve_left hx⟩ : A₂) =
        e₂.symm ⟨y, y.2.resolve_left hy⟩ from Subtype.ext (hgr y hy), e₂.apply_symm_apply]
  · intro x₁ x₂; change (f x₁ : ℝ) ≤ (f x₂ : ℝ) ↔ (x₁ : ℝ) ≤ (x₂ : ℝ)
    by_cases hx1 : (x₁ : ℝ) ∈ A₁ <;> by_cases hx2 : (x₂ : ℝ) ∈ A₁
    · rw [hfl x₁ hx1, hfl x₂ hx2]; exact e₁.le_iff_le (x := ⟨x₁, hx1⟩) (y := ⟨x₂, hx2⟩)
    · rw [hfl x₁ hx1, hfr x₂ hx2]; exact iff_of_true
        (hB _ (e₁ ⟨x₁, hx1⟩).2 _ (e₂ ⟨x₂, x₂.2.resolve_left hx2⟩).2).le
        (hA _ hx1 _ (x₂.2.resolve_left hx2)).le
    · rw [hfr x₁ hx1, hfl x₂ hx2]; exact iff_of_false
        (not_le_of_gt (hB _ (e₁ ⟨x₂, hx2⟩).2 _ (e₂ ⟨x₁, x₁.2.resolve_left hx1⟩).2))
        (not_le_of_gt (hA _ hx2 _ (x₁.2.resolve_left hx1)))
    · rw [hfr x₁ hx1, hfr x₂ hx2]
      exact e₂.le_iff_le (x := ⟨x₁, x₁.2.resolve_left hx1⟩) (y := ⟨x₂, x₂.2.resolve_left hx2⟩)

private lemma nat_floor_one_div_eq {n : ℕ} {x : ℝ}
    (h1 : 1 / (3 * (n : ℝ) + 3) ≤ x) (h2 : x ≤ 1 / (3 * (n : ℝ) + 1)) :
    Nat.floor ((1 / x - 1) / 3) = n := by
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) h1
  have hinv1 : 3 * (n : ℝ) + 1 ≤ 1 / x := (le_one_div (by positivity) hxpos).mpr h2
  have hinv2 : 1 / x ≤ 3 * (n : ℝ) + 3 := (one_div_le hxpos (by positivity)).mpr h1
  rw [Nat.floor_eq_iff (by linarith)]; constructor <;> linarith

private lemma combLatticeL_mem_block_floor {n : ℕ} {x : ℝ}
    (hx : x ∈ ({1 / (3 * n + 1 : ℝ)} ∪ Set.Icc (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ)))) :
    Nat.floor ((1 / x - 1) / 3) = n := by
  refine nat_floor_one_div_eq ?_ ?_
  · rcases hx with rfl | ⟨ha, _⟩
    · exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · exact ha
  · rcases hx with rfl | ⟨_, hb⟩
    · rfl
    · exact hb.trans (one_div_le_one_div_of_le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma combLatticeM_mem_block_floor {n : ℕ} {y : ℝ}
    (hy : y ∈ (Set.Icc (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ)) ∪ {1 / (3 * n + 3 : ℝ)})) :
    Nat.floor ((1 / y - 1) / 3) = n := by
  refine nat_floor_one_div_eq ?_ ?_
  · rcases hy with ⟨ha, _⟩ | rfl
    · exact (one_div_le_one_div_of_le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans ha
    · rfl
  · rcases hy with ⟨_, hb⟩ | rfl
    · exact hb
    · exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma combLatticeL_piece_iff (n : ℕ) (x : ℝ) :
    (x ∈ ({1 / (3 * n + 1 : ℝ)} ∪ Set.Icc (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ)))) ↔
      (x = 1 / (3 * n + 1 : ℝ) ∨ x = 1 / (3 * n + 3 : ℝ) ∨
        x ∈ Set.Ioc (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ))) := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact (eq_or_lt_of_le h1).elim
        (fun h ↦ Or.inr (Or.inl h.symm)) fun h ↦ Or.inr (Or.inr ⟨h, h2⟩)
  · rintro (rfl | rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨le_rfl, one_div_le_one_div_of_le (by positivity) (by linarith)⟩
    · exact Or.inr ⟨h1.le, h2⟩

private lemma combLatticeM_piece_iff (n : ℕ) (y : ℝ) :
    (y ∈ (Set.Icc (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ)) ∪ {1 / (3 * n + 3 : ℝ)})) ↔
      (y = 1 / (3 * n + 3 : ℝ) ∨ y = 1 / (3 * n + 2 : ℝ) ∨
        y ∈ Set.Ioc (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ))) := by
  constructor
  · rintro (⟨h1, h2⟩ | rfl)
    · exact (eq_or_lt_of_le h1).elim
        (fun h ↦ Or.inr (Or.inl h.symm)) fun h ↦ Or.inr (Or.inr ⟨h, h2⟩)
    · exact Or.inl rfl
  · rintro (rfl | rfl | ⟨h1, h2⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨le_rfl, one_div_le_one_div_of_le (by positivity) (by linarith)⟩
    · exact Or.inl ⟨h1.le, h2⟩

private lemma iic_combLatticeL_singleton (n : ℕ) :
    {x : ℝ | x ∈ combLatticeL ∧ x ≤ 1 / (3 * n + 1 : ℝ)} =
      {0} ∪ ⋃ k : ℕ,
        Set.Icc
          (if Even k then 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 1)
           else 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 3))
          (if Even k then 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 1)
           else 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 2)) := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_combLatticeL_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨rfl | ⟨m, hm⟩, hle⟩
    · exact Or.inl rfl
    · right
      have hnm : n ≤ m := by
        by_contra hlt
        have hgt : m < n := Nat.lt_of_not_ge hlt
        have hx1 : 1 / (3 * (m : ℝ) + 3) ≤ x := by
          rcases hm with rfl | ⟨ha, _⟩
          · exact one_div_le_one_div_of_le (by positivity) (by linarith)
          · exact ha
        have hmnR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hgt
        have hlt2 : 1 / (3 * (n : ℝ) + 1) < 1 / (3 * (m : ℝ) + 3) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rcases hm with rfl | ⟨h1, h2⟩
      · have hev : Even (2 * j) := ⟨j, by omega⟩
        have hdiv : (2 * j) / 2 = j := by omega
        exact ⟨2 * j, by simp [hev, hdiv]⟩
      · have hnot : ¬ Even (2 * j + 1) := by simp
        have hdiv : (2 * j + 1) / 2 = j := by omega
        refine ⟨2 * j + 1, ?_⟩
        rw [ite_eq_right hnot, ite_eq_right hnot, hdiv]
        exact ⟨h1, h2⟩
  · rintro (rfl | ⟨k, h1, h2⟩)
    · exact ⟨Or.inl rfl, by positivity⟩
    · refine ⟨Or.inr ?_, h2.trans (by
        split_ifs <;> apply one_div_le_one_div_of_le (by positivity) <;>
          linarith [show (n : ℝ) ≤ (n + k / 2 : ℕ) by
            exact_mod_cast Nat.le_add_right n (k / 2)])⟩
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hev : Even (j + j) := ⟨j, rfl⟩
        rw [ite_eq_left hev, show (j + j) / 2 = j by omega] at h1 h2
        exact ⟨n + j, Or.inl (le_antisymm h2 h1)⟩
      · have hnot : ¬ Even (2 * j + 1) := by simp
        rw [ite_eq_right hnot, show (2 * j + 1) / 2 = j by omega] at h1 h2
        exact ⟨n + j, Or.inr ⟨h1, h2⟩⟩

private lemma iic_combLatticeM_singleton (n : ℕ) :
    {y : ℝ | y ∈ combLatticeM ∧ y ≤ 1 / (3 * n + 3 : ℝ)} =
      {0} ∪ ⋃ k : ℕ,
        Set.Icc
          (if Even k then 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 3)
           else 1 / (3 * ((n + 1 + k / 2 : ℕ) : ℝ) + 2))
          (if Even k then 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 3)
           else 1 / (3 * ((n + 1 + k / 2 : ℕ) : ℝ) + 1)) := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_combLatticeM_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨rfl | ⟨m, hm⟩, hle⟩
    · exact Or.inl rfl
    · right
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        have hy1 : 1 / (3 * (m : ℝ) + 3) ≤ y := by
          rcases hm with ⟨ha, _⟩ | rfl
          · exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans ha
          · rfl
        have hmnR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        have hlt2 : 1 / (3 * (n : ℝ) + 3) < 1 / (3 * (m : ℝ) + 3) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      · rcases hm with ⟨ha, _⟩ | rfl
        · exact absurd (lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) (by linarith))
            (ha.trans hle)) (lt_irrefl _)
        · exact ⟨0, by simp⟩
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
        have hmj : m = n + 1 + j := by omega
        subst hmj
        rcases hm with ⟨h1, h2⟩ | rfl
        · have hnot : ¬ Even (2 * j + 1) := by simp
          have hdiv : (2 * j + 1) / 2 = j := by omega
          refine ⟨2 * j + 1, ?_⟩
          rw [ite_eq_right hnot, ite_eq_right hnot, hdiv]
          exact ⟨h1, h2⟩
        · have hev : Even (2 * (j + 1)) := ⟨j + 1, by omega⟩
          have hdiv : 2 * (j + 1) / 2 = j + 1 := by omega
          refine ⟨2 * (j + 1), ?_⟩
          rw [ite_eq_left hev, ite_eq_left hev, hdiv]
          exact ⟨le_of_eq (by push_cast; ring), le_of_eq (by push_cast; ring)⟩
  · rintro (rfl | ⟨k, h1, h2⟩)
    · exact ⟨Or.inl rfl, by positivity⟩
    · refine ⟨Or.inr ?_, h2.trans ?_⟩
      · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have hev : Even (j + j) := ⟨j, rfl⟩
          rw [ite_eq_left hev, show (j + j) / 2 = j by omega] at h1 h2
          exact ⟨n + j, Or.inr (le_antisymm h2 h1)⟩
        · have hnot : ¬ Even (2 * j + 1) := by simp
          rw [ite_eq_right hnot, show (2 * j + 1) / 2 = j by omega] at h1 h2
          exact ⟨n + 1 + j, Or.inl ⟨h1, h2⟩⟩
      · split_ifs
        · exact one_div_le_one_div_of_le (by positivity)
            (by have : (n : ℝ) ≤ (n + k / 2 : ℕ) := by exact_mod_cast Nat.le_add_right n (k / 2)
                linarith)
        · exact one_div_le_one_div_of_le (by positivity)
            (by have : (n : ℝ) + 1 ≤ (n + 1 + k / 2 : ℕ) := by
                  exact_mod_cast Nat.le_add_right (n + 1) (k / 2)
                linarith)

private noncomputable def tailOrderIso (m n : ℕ) :
    ({x : ℝ | x ∈ combLatticeL ∧ x ≤ 1 / (3 * m + 1 : ℝ)} : Set ℝ) ≃o
      ({y : ℝ | y ∈ combLatticeM ∧ y ≤ 1 / (3 * n + 3 : ℝ)} : Set ℝ) :=
  let l : ℕ → ℝ := fun k ↦
    if Even k then 1 / (3 * ((m + k / 2 : ℕ) : ℝ) + 1)
    else 1 / (3 * ((m + k / 2 : ℕ) : ℝ) + 3)
  let r : ℕ → ℝ := fun k ↦
    if Even k then 1 / (3 * ((m + k / 2 : ℕ) : ℝ) + 1)
    else 1 / (3 * ((m + k / 2 : ℕ) : ℝ) + 2)
  let l' : ℕ → ℝ := fun k ↦
    if Even k then 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 3)
    else 1 / (3 * ((n + 1 + k / 2 : ℕ) : ℝ) + 2)
  let r' : ℕ → ℝ := fun k ↦
    if Even k then 1 / (3 * ((n + k / 2 : ℕ) : ℝ) + 3)
    else 1 / (3 * ((n + 1 + k / 2 : ℕ) : ℝ) + 1)
  have hlr : ∀ k, l k ≤ r k := fun k ↦ by
    dsimp [l, r]; split_ifs
    · exact le_rfl
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlr' : ∀ k, l' k ≤ r' k := fun k ↦ by
    dsimp [l', r']; split_ifs
    · exact le_rfl
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hl_pos : ∀ k, 0 < l k := fun k ↦ by dsimp [l]; split_ifs <;> positivity
  have hl'_pos : ∀ k, 0 < l' k := fun k ↦ by dsimp [l']; split_ifs <;> positivity
  have hdec : ∀ k, r (k + 1) < l k := fun k ↦ by
    dsimp [l, r]; rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hk1 : ¬ Even (j + j + 1) := by simp [Nat.even_add_one]
      have hev : Even (j + j) := ⟨j, rfl⟩
      rw [ite_eq_left hev, ite_eq_right hk1, show (j + j + 1) / 2 = j by omega,
        show (j + j) / 2 = j by omega]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · have hnot : ¬ Even (2 * j + 1) := by simp
      have hev1 : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      rw [ite_eq_right hnot, ite_eq_left hev1,
        show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega]
      exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have hdec' : ∀ k, r' (k + 1) < l' k := fun k ↦ by
    dsimp [l', r']; rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hk1 : ¬ Even (j + j + 1) := by simp [Nat.even_add_one]
      have hev : Even (j + j) := ⟨j, rfl⟩
      rw [ite_eq_left hev, ite_eq_right hk1, show (j + j + 1) / 2 = j by omega,
        show (j + j) / 2 = j by omega]
      exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    · have hnot : ¬ Even (2 * j + 1) := by simp
      have hev1 : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      rw [ite_eq_right hnot, ite_eq_left hev1,
        show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega]
      exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have hdeg : ∀ k, l k = r k ↔ l' k = r' k := fun k ↦ by
    dsimp [l, r, l', r']; rcases Nat.even_or_odd k with hk | hk
    · simp [hk]
    · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot]
      exact iff_of_false (one_div_lt_one_div_of_lt (by positivity) (by linarith)).ne
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)).ne
  (Set.orderIsoOfEq _ _ (iic_combLatticeL_singleton m)).trans
    ((iccChainOrderIso hlr hl_pos hdec hlr' hl'_pos hdec' hdeg).trans
      (Set.orderIsoOfEq _ _ (iic_combLatticeM_singleton n)).symm)

private lemma iic_combLatticeL_eq_tail_union (n : ℕ) {a : ℝ}
    (ha1 : 1 / (3 * n + 3 : ℝ) ≤ a) (ha2 : a ≤ 1 / (3 * n + 2 : ℝ)) :
    {x : ℝ | x ∈ combLatticeL ∧ x ≤ a} =
      {x : ℝ | x ∈ combLatticeL ∧ x ≤ 1 / (3 * (n + 1 : ℕ) + 1 : ℝ)} ∪
        Set.Icc (1 / (3 * n + 3 : ℝ)) a := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨rfl | hxU, hxa⟩
    · exact Or.inl ⟨Or.inl rfl, by positivity⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxU
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exfalso
        have hx1 : 1 / (3 * (m : ℝ) + 3) ≤ x := by
          rcases hm with rfl | ⟨hlo, _⟩
          · exact one_div_le_one_div_of_le (by positivity) (by linarith)
          · exact hlo
        have hmnR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        have hlt2 : 1 / (3 * (n : ℝ) + 2) < 1 / (3 * (m : ℝ) + 3) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      · rcases hm with rfl | ⟨hlo, _⟩
        · exact absurd (lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) (by linarith))
            (hxa.trans ha2)) (lt_irrefl _)
        · exact Or.inr ⟨hlo, hxa⟩
      · refine Or.inl ⟨Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩), ?_⟩
        have hx2 : x ≤ 1 / (3 * (m : ℝ) + 1) := by
          rcases hm with rfl | ⟨_, hhi⟩
          · rfl
          · exact hhi.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
        have hnmR : (n + 1 : ℝ) ≤ m := by exact_mod_cast hgt
        exact hx2.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  · rintro (⟨hxL, hxle⟩ | ⟨hlo, hhi⟩)
    · exact ⟨hxL, hxle.trans
        ((one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)).trans ha1)⟩
    · exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hlo, hhi.trans ha2⟩⟩), hhi⟩

private lemma iic_combLatticeM_eq_tail_union (n : ℕ) {b : ℝ}
    (hb1 : 1 / (3 * n + 2 : ℝ) ≤ b) (hb2 : b ≤ 1 / (3 * n + 1 : ℝ)) :
    {y : ℝ | y ∈ combLatticeM ∧ y ≤ b} =
      {y : ℝ | y ∈ combLatticeM ∧ y ≤ 1 / (3 * n + 3 : ℝ)} ∪
        Set.Icc (1 / (3 * n + 2 : ℝ)) b := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨rfl | hyU, hyb⟩
    · exact Or.inl ⟨Or.inl rfl, by positivity⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hyU
      rcases lt_trichotomy m n with hlt | heq | hgt
      · exfalso
        have hy1 : 1 / (3 * (m : ℝ) + 3) ≤ y := by
          rcases hm with ⟨hlo, _⟩ | rfl
          · exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hlo
          · rfl
        have hmnR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        have hlt2 : 1 / (3 * (n : ℝ) + 1) < 1 / (3 * (m : ℝ) + 3) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      · subst heq
        rcases hm with ⟨hlo, _⟩ | rfl
        · exact Or.inr ⟨hlo, hyb⟩
        · exact Or.inl ⟨Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr rfl⟩), le_rfl⟩
      · refine Or.inl ⟨Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩), ?_⟩
        have hy2 : y ≤ 1 / (3 * (m : ℝ) + 1) := by
          rcases hm with ⟨_, hhi⟩ | rfl
          · exact hhi
          · exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hnmR : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
        exact hy2.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  · rintro (⟨hyM, hyle⟩ | ⟨hlo, hhi⟩)
    · exact ⟨hyM, hyle.trans ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hb1)⟩
    · exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hlo, hhi.trans hb2⟩⟩), hhi⟩

private lemma interval_downset_iso (n : ℕ) {a b : ℝ}
    (ha1 : 1 / (3 * n + 3 : ℝ) ≤ a) (ha2 : a ≤ 1 / (3 * n + 2 : ℝ))
    (hb1 : 1 / (3 * n + 2 : ℝ) ≤ b) (hb2 : b ≤ 1 / (3 * n + 1 : ℝ))
    (haM : a ∈ combLatticeL) (hbM : b ∈ combLatticeM)
    (hdeg0 : (1 / (3 * n + 3 : ℝ) = a) ↔ (1 / (3 * n + 2 : ℝ) = b)) :
    Nonempty (Set.Iic (⟨a, haM⟩ : combLatticeL) ≃o Set.Iic (⟨b, hbM⟩ : combLatticeM)) := by
  have hA : ∀ x ∈ ({x : ℝ | x ∈ combLatticeL ∧ x ≤ 1 / (3 * (n + 1 : ℕ) + 1 : ℝ)} : Set ℝ),
      ∀ y ∈ Set.Icc (1 / (3 * n + 3 : ℝ)) a, x < y := fun _ hx _ hy ↦
    lt_of_le_of_lt hx.2 (lt_of_lt_of_le
      (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)) hy.1)
  have hB : ∀ x ∈ ({y : ℝ | y ∈ combLatticeM ∧ y ≤ 1 / (3 * n + 3 : ℝ)} : Set ℝ),
      ∀ y ∈ Set.Icc (1 / (3 * n + 2 : ℝ)) b, x < y := fun _ hx _ hy ↦
    lt_of_le_of_lt hx.2 (lt_of_lt_of_le
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hy.1)
  refine ⟨((setIicOrderIso ⟨a, haM⟩).trans
      (Set.orderIsoOfEq _ _ (iic_combLatticeL_eq_tail_union n ha1 ha2))).trans
    ((unionSplitOrderIso hA hB (tailOrderIso (n + 1) n) (iccOrderIsoOfIcc ha1 hb1 hdeg0)).trans
      ((Set.orderIsoOfEq _ _ (iic_combLatticeM_eq_tail_union n hb1 hb2)).symm.trans
        (setIicOrderIso ⟨b, hbM⟩).symm))⟩

private noncomputable def combLToMVal (x : ℝ) : ℝ :=
  if x = 0 then 0
  else
    let n := Nat.floor ((1 / x - 1) / 3)
    if x = 1 / (3 * n + 1 : ℝ) then 1 / (3 * n + 3 : ℝ)
    else if x = 1 / (3 * n + 3 : ℝ) then 1 / (3 * n + 2 : ℝ)
    else rescale (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ))
      (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ)) x

private noncomputable def combMToLVal (y : ℝ) : ℝ :=
  if y = 0 then 0
  else
    let n := Nat.floor ((1 / y - 1) / 3)
    if y = 1 / (3 * n + 3 : ℝ) then 1 / (3 * n + 1 : ℝ)
    else if y = 1 / (3 * n + 2 : ℝ) then 1 / (3 * n + 3 : ℝ)
    else rescale (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ))
      (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ)) y

private noncomputable def combLToM (x : combLatticeL) : combLatticeM :=
  ⟨combLToMVal (x : ℝ), by
    by_cases hx0 : (x : ℝ) = 0
    · simp only [combLToMVal, ite_eq_left hx0]; exact Or.inl rfl
    · unfold combLToMVal; rw [ite_eq_right hx0]; dsimp only
      let n := Nat.floor ((1 / (x : ℝ) - 1) / 3)
      split_ifs with hx1 hx2
      · exact Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr rfl⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl
          ⟨le_rfl, one_div_le_one_div_of_le (by positivity) (by linarith)⟩⟩)
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (x.2.resolve_left hx0)
        have hm' := hm; rw [(combLatticeL_mem_block_floor hm).symm] at hm'
        rcases (combLatticeL_piece_iff n (x : ℝ)).mp hm' with h1 | h2 | h3
        · exact absurd h1 hx1
        · exact absurd h2 hx2
        · have hmem := rescale_mem_Ioc (one_div_lt_one_div_of_lt (by positivity)
            (by linarith : (3 * (n : ℝ) + 2) < 3 * n + 3))
            (one_div_lt_one_div_of_lt (by positivity)
              (by linarith : (3 * (n : ℝ) + 1) < 3 * n + 2)) h3
          exact Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hmem.1.le, hmem.2⟩⟩)⟩

private noncomputable def combMToL (y : combLatticeM) : combLatticeL :=
  ⟨combMToLVal (y : ℝ), by
    by_cases hy0 : (y : ℝ) = 0
    · simp only [combMToLVal, ite_eq_left hy0]; exact Or.inl rfl
    · unfold combMToLVal; rw [ite_eq_right hy0]; dsimp only
      let n := Nat.floor ((1 / (y : ℝ) - 1) / 3)
      split_ifs with hy1 hy2
      · exact Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl rfl⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr
          ⟨le_rfl, one_div_le_one_div_of_le (by positivity) (by linarith)⟩⟩)
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (y.2.resolve_left hy0)
        have hm' := hm; rw [(combLatticeM_mem_block_floor hm).symm] at hm'
        rcases (combLatticeM_piece_iff n (y : ℝ)).mp hm' with h1 | h2 | h3
        · exact absurd h1 hy1
        · exact absurd h2 hy2
        · have hmem := rescale_mem_Ioc (one_div_lt_one_div_of_lt (by positivity)
            (by linarith : (3 * (n : ℝ) + 1) < 3 * n + 2))
            (one_div_lt_one_div_of_lt (by positivity)
              (by linarith : (3 * (n : ℝ) + 2) < 3 * n + 3)) h3
          exact Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hmem.1.le, hmem.2⟩⟩)⟩

private lemma combLToM_zero {x : combLatticeL} (h : (x : ℝ) = 0) : (combLToM x : ℝ) = 0 := by
  simp [combLToM, combLToMVal, h]

private lemma combMToL_zero {y : combLatticeM} (h : (y : ℝ) = 0) : (combMToL y : ℝ) = 0 := by
  simp [combMToL, combMToLVal, h]

private lemma combLToM_singleton {x : combLatticeL} {n : ℕ} (hx : (x : ℝ) = 1 / (3 * n + 1 : ℝ)) :
    (combLToM x : ℝ) = 1 / (3 * n + 3 : ℝ) := by
  have hx0 : (x : ℝ) ≠ 0 := hx ▸ by positivity
  have hfl : Nat.floor ((1 / (x : ℝ) - 1) / 3) = n := combLatticeL_mem_block_floor (Or.inl hx)
  change combLToMVal (x : ℝ) = _; unfold combLToMVal
  rw [ite_eq_right hx0]; dsimp only; rw [hfl, ite_eq_left hx]

private lemma combMToL_singleton {y : combLatticeM} {n : ℕ} (hy : (y : ℝ) = 1 / (3 * n + 3 : ℝ)) :
    (combMToL y : ℝ) = 1 / (3 * n + 1 : ℝ) := by
  have hy0 : (y : ℝ) ≠ 0 := hy ▸ by positivity
  have hfl : Nat.floor ((1 / (y : ℝ) - 1) / 3) = n := combLatticeM_mem_block_floor (Or.inr hy)
  change combMToLVal (y : ℝ) = _; unfold combMToLVal
  rw [ite_eq_right hy0]; dsimp only; rw [hfl, ite_eq_left hy]

private lemma combLToM_left {x : combLatticeL} {n : ℕ} (hx : (x : ℝ) = 1 / (3 * n + 3 : ℝ)) :
    (combLToM x : ℝ) = 1 / (3 * n + 2 : ℝ) := by
  have hx0 : (x : ℝ) ≠ 0 := hx ▸ by positivity
  have hne1 : (x : ℝ) ≠ 1 / (3 * n + 1 : ℝ) :=
    hx ▸ (one_div_lt_one_div_of_lt (by positivity) (by linarith)).ne
  have hfl : Nat.floor ((1 / (x : ℝ) - 1) / 3) = n := combLatticeL_mem_block_floor
    (Or.inr ⟨hx.ge, hx ▸ one_div_le_one_div_of_le (by positivity) (by linarith)⟩)
  change combLToMVal (x : ℝ) = _; unfold combLToMVal
  rw [ite_eq_right hx0]; dsimp only; rw [hfl, ite_eq_right hne1, ite_eq_left hx]

private lemma combMToL_left {y : combLatticeM} {n : ℕ} (hy : (y : ℝ) = 1 / (3 * n + 2 : ℝ)) :
    (combMToL y : ℝ) = 1 / (3 * n + 3 : ℝ) := by
  have hy0 : (y : ℝ) ≠ 0 := hy ▸ by positivity
  have hne1 : (y : ℝ) ≠ 1 / (3 * n + 3 : ℝ) :=
    hy ▸ (one_div_lt_one_div_of_lt (by positivity) (by linarith)).ne'
  have hfl : Nat.floor ((1 / (y : ℝ) - 1) / 3) = n := combLatticeM_mem_block_floor
    (Or.inl ⟨hy.ge, hy ▸ one_div_le_one_div_of_le (by positivity) (by linarith)⟩)
  change combMToLVal (y : ℝ) = _; unfold combMToLVal
  rw [ite_eq_right hy0]; dsimp only; rw [hfl, ite_eq_right hne1, ite_eq_left hy]

private lemma combLToM_Ioc {x : combLatticeL} {n : ℕ}
    (hx : (x : ℝ) ∈ Set.Ioc (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ))) :
    (combLToM x : ℝ) = rescale (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ))
      (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ)) (x : ℝ) := by
  have hx0 : (x : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hx.1.le)
  have hne1 : (x : ℝ) ≠ 1 / (3 * n + 1 : ℝ) :=
    (lt_of_le_of_lt hx.2 (one_div_lt_one_div_of_lt (by positivity) (by linarith))).ne
  have hne2 : (x : ℝ) ≠ 1 / (3 * n + 3 : ℝ) := hx.1.ne'
  have hfl : Nat.floor ((1 / (x : ℝ) - 1) / 3) = n :=
    combLatticeL_mem_block_floor (Or.inr ⟨hx.1.le, hx.2⟩)
  change combLToMVal (x : ℝ) = _; unfold combLToMVal
  rw [ite_eq_right hx0]; dsimp only; rw [hfl, ite_eq_right hne1, ite_eq_right hne2]

private lemma combMToL_Ioc {y : combLatticeM} {n : ℕ}
    (hy : (y : ℝ) ∈ Set.Ioc (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ))) :
    (combMToL y : ℝ) = rescale (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ))
      (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ)) (y : ℝ) := by
  have hy0 : (y : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hy.1.le)
  have hne1 : (y : ℝ) ≠ 1 / (3 * n + 3 : ℝ) :=
    (lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hy.1).ne'
  have hne2 : (y : ℝ) ≠ 1 / (3 * n + 2 : ℝ) := hy.1.ne'
  have hfl : Nat.floor ((1 / (y : ℝ) - 1) / 3) = n :=
    combLatticeM_mem_block_floor (Or.inl ⟨hy.1.le, hy.2⟩)
  change combMToLVal (y : ℝ) = _; unfold combMToLVal
  rw [ite_eq_right hy0]; dsimp only; rw [hfl, ite_eq_right hne1, ite_eq_right hne2]

/-- There exists a bijection `α : combLatticeL ≃ combLatticeM` such that for every
`a : combLatticeL`, the down-sets `Set.Iic a` and `Set.Iic (α a)` are order-isomorphic. -/
theorem exists_bij_downset_combLatticeL_combLatticeM :
    ∃ α : combLatticeL ≃ combLatticeM,
      ∀ a : combLatticeL, Nonempty (Set.Iic a ≃o Set.Iic (α a)) := by
  have hlt1 : ∀ n : ℕ, 1 / (3 * n + 3 : ℝ) < 1 / (3 * n + 2 : ℝ) := fun n ↦
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hlt2 : ∀ n : ℕ, 1 / (3 * n + 2 : ℝ) < 1 / (3 * n + 1 : ℝ) := fun n ↦
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨⟨combLToM, combMToL, ?_, ?_⟩, ?_⟩
  · intro x; by_cases hx0 : (x : ℝ) = 0
    · exact Subtype.ext ((combMToL_zero (combLToM_zero hx0)).trans hx0.symm)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (x.2.resolve_left hx0)
      rcases (combLatticeL_piece_iff n (x : ℝ)).mp hn with hx1 | hx2 | hx3
      · exact Subtype.ext ((combMToL_singleton (combLToM_singleton hx1)).trans hx1.symm)
      · exact Subtype.ext ((combMToL_left (combLToM_left hx2)).trans hx2.symm)
      · have hy := rescale_mem_Ioc (hlt1 n) (hlt2 n) hx3
        rw [← combLToM_Ioc hx3] at hy
        exact Subtype.ext ((combMToL_Ioc hy).trans (by
          rw [combLToM_Ioc hx3]
          exact rescale_comp_inv (iff_of_false (hlt1 n).ne (hlt2 n).ne) ⟨hx3.1.le, hx3.2⟩))
  · intro y; by_cases hy0 : (y : ℝ) = 0
    · exact Subtype.ext ((combLToM_zero (combMToL_zero hy0)).trans hy0.symm)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (y.2.resolve_left hy0)
      rcases (combLatticeM_piece_iff n (y : ℝ)).mp hn with hy1 | hy2 | hy3
      · exact Subtype.ext ((combLToM_singleton (combMToL_singleton hy1)).trans hy1.symm)
      · exact Subtype.ext ((combLToM_left (combMToL_left hy2)).trans hy2.symm)
      · have hx := rescale_mem_Ioc (hlt2 n) (hlt1 n) hy3
        rw [← combMToL_Ioc hy3] at hx
        exact Subtype.ext ((combLToM_Ioc hx).trans (by
          rw [combMToL_Ioc hy3]
          exact rescale_comp_inv (iff_of_false (hlt2 n).ne (hlt1 n).ne) ⟨hy3.1.le, hy3.2⟩))
  · intro a; change Nonempty (Set.Iic a ≃o Set.Iic (combLToM a))
    by_cases ha0 : (a : ℝ) = 0
    · rw [(Subtype.ext (combLToM_zero ha0) : combLToM a = ⊥), (Subtype.ext ha0 : a = ⊥)]
      exact ⟨{
        toFun := fun _ ↦ ⟨⊥, le_rfl⟩, invFun := fun _ ↦ ⟨⊥, le_rfl⟩
        left_inv := fun x ↦ Subtype.ext (le_bot_iff.mp (Set.mem_Iic.mp x.2)).symm
        right_inv := fun y ↦ Subtype.ext (le_bot_iff.mp (Set.mem_Iic.mp y.2)).symm
        map_rel_iff' := fun {x y} ↦ by
          have hx : x = ⟨⊥, le_rfl⟩ := Subtype.ext (le_bot_iff.mp (Set.mem_Iic.mp x.2))
          have hy : y = ⟨⊥, le_rfl⟩ := Subtype.ext (le_bot_iff.mp (Set.mem_Iic.mp y.2))
          subst hx; subst hy; simp }⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (a.2.resolve_left ha0)
      rcases (combLatticeL_piece_iff n (a : ℝ)).mp hn with ha1 | ha2 | ha3
      · let a' : combLatticeL := ⟨1 / (3 * n + 1 : ℝ), Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl rfl⟩)⟩
        let b' : combLatticeM := ⟨1 / (3 * n + 3 : ℝ), Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr rfl⟩)⟩
        rw [(Subtype.ext ha1 : a = a'), (Subtype.ext (combLToM_singleton rfl) : combLToM a' = b')]
        exact ⟨((setIicOrderIso a').trans (tailOrderIso n n)).trans (setIicOrderIso b').symm⟩
      · have hto : combLToM a = ⟨1 / (3 * n + 2 : ℝ), Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl
            ⟨le_rfl, (hlt2 n).le⟩⟩)⟩ := Subtype.ext (combLToM_left ha2)
        rw [hto, (Subtype.ext ha2 : a = ⟨1 / (3 * n + 3 : ℝ), ha2 ▸ a.2⟩)]
        exact interval_downset_iso n le_rfl (hlt1 n).le le_rfl (hlt2 n).le _ _ (by simp)
      · have hmem := rescale_mem_Ioc (hlt1 n) (hlt2 n) ha3
        have hto : combLToM a = ⟨rescale (1 / (3 * n + 3 : ℝ)) (1 / (3 * n + 2 : ℝ))
            (1 / (3 * n + 2 : ℝ)) (1 / (3 * n + 1 : ℝ)) (a : ℝ),
            Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hmem.1.le, hmem.2⟩⟩)⟩ :=
          Subtype.ext (combLToM_Ioc ha3)
        rw [hto]
        exact interval_downset_iso n ha3.1.le ha3.2 hmem.1.le hmem.2 a.2 _
          ⟨fun h ↦ absurd h ha3.1.ne, fun h ↦ absurd h hmem.1.ne⟩

end CombDownsets

end Papers.arxiv_2407_21129
