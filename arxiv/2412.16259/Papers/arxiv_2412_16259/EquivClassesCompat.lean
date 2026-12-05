module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Young diagrams, deformed
   Calogero-Moser systems and Cayley graphs", arXiv:2412.16259 (v1),
   https://arxiv.org/abs/2412.16259. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16259.EquivClasses

/-!
# Cyclic Equivalence Compatibility of Corner Steps on $[X \times \mathbb{Z}]$

This module proves the well-definedness compatibility lemma `outerCorner_cycle_compat` needed for
Theorem `\ref{shg}` (Subsection 2.4 `\label{itr3}`) of Ian M. Musson,
*Young diagrams, deformed Calogero-Moser systems and Cayley graphs* (`arXiv:2412.16259v1`):
if $(\lambda, i n + j m) \sim (\lambda', i' n + j' m)$ in $X \times \mathbb{Z}$ and
$\lambda \in X_{\eta^i \nu^j r}$, $\lambda' \in X_{\eta^{i'} \nu^{j'} r}$, then
$(\lambda * \eta^i \nu^j r, i n + j m) \sim (\lambda' * \eta^{i'} \nu^{j'} r, i' n + j' m)$.

## Main declarations

- `Papers.arxiv_2412_16259.partIntRel_of_mk_eq`: equivalence relation extraction from quotient
  equality in `PartIntQuot`.
- `Papers.arxiv_2412_16259.outerCorner_cycle_compat`: cyclic invariance of `cornerStep` along
  equivalence classes in $[X \times \mathbb{Z}]$.

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 2.4 `\label{itr3}`,
  Theorem `\ref{shg}`, `\eqref{sy1}`, `\eqref{dyx}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

open CategoryTheory LieSuperalgebra

section GroupoidActionF

theorem partIntRel_of_mk_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p q : RectPartition n m × ℤ}
    (h : mkPartIntClass hn hm p.1 p.2 = mkPartIntClass hn hm q.1 q.2) :
    PartIntRel hn hm p q := by
  have hlift : Quot.lift (fun x ↦ PartIntRel hn hm p x)
      (fun a b hab ↦ propext
        ⟨fun h1 ↦ Relation.EqvGen.trans _ _ _ h1 hab,
         fun h1 ↦ Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hab)⟩)
      (mkPartIntClass hn hm q.1 q.2) := by
    rw [← h]
    exact Relation.EqvGen.refl _
  exact hlift

private def fCount {n m : ℕ} [NeZero (n + m)] (b : Bool) (word : BorderWord n m) (p : ℕ) : ℕ :=
  ((Finset.range (if b then p else p + 1)).filter
    (fun u ↦ word.1 ⟨u % (n + m), Nat.mod_lt u (NeZero.pos (n + m))⟩ = false)).card

private theorem fCount_exact {n m : ℕ} (b : Bool) (mu : RectPartition n m)
    (row : Fin n) (col : Fin m)
    (hcorn : if b then mu.IsOuterCorner row col else mu.IsInnerCorner row col) :
    have : NeZero (n + m) := ⟨by have := row.2; omega⟩
    fCount b (partToWord mu) (row.1 + col.1) = row.1 := by
  have : NeZero (n + m) := ⟨by have := row.2; omega⟩
  dsimp only [fCount]
  have hpos_row : (partDownPos mu row).1 = if b then row.1 + col.1 else row.1 + col.1 + 1 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcorn ⊢
      simp only [partDownPos_def]; rw [hcorn.1]; omega
    · simp only [↓reduceIte] at hcorn ⊢
      simp only [partDownPos_def]; rw [hcorn.1]
  have hfilt : (Finset.range (if b then row.1 + col.1 else row.1 + col.1 + 1)).filter
      (fun u ↦ (partToWord mu).1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false) =
      (Finset.univ.filter (fun q : Fin n ↦ q.1 < row.1)).image
        (fun q : Fin n ↦ (partDownPos mu q).1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    have hbound_lt : (if b then row.1 + col.1 else row.1 + col.1 + 1) < n + m := by
      have := row.2; have := col.2; split_ifs <;> omega
    constructor
    · rintro ⟨hu, hw⟩
      simp only [partToWord_def, decide_eq_false_iff_not, Classical.not_not,
        Nat.mod_eq_of_lt (by omega : u < n + m)] at hw
      rcases Finset.mem_image.mp hw with ⟨q, _, hq⟩
      have hq_val : (partDownPos mu q).1 = u := congrArg Fin.val hq
      refine ⟨q, ?_, hq_val⟩
      by_contra hge
      have hmono := (partDownPos_strictMono mu).monotone
        (by simp only [Fin.le_def]; omega : row ≤ q)
      split_ifs at hu hpos_row <;> omega
    · rintro ⟨q, hq_lt, rfl⟩
      have hlt_strict : (partDownPos mu q).1 < (partDownPos mu row).1 :=
        (partDownPos_strictMono mu) (by simp only [Fin.lt_def]; exact hq_lt)
      refine ⟨by split_ifs at hpos_row ⊢ <;> omega, ?_⟩
      simp only [partToWord_def, decide_eq_false_iff_not, Classical.not_not,
        Nat.mod_eq_of_lt (partDownPos mu q).2]
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  rw [hfilt, Finset.card_image_of_injective _
    (fun q₁ q₂ h ↦ (partDownPos_strictMono mu).injective (Fin.ext h))]
  calc
    (Finset.univ.filter (fun q : Fin n ↦ q.1 < row.1)).card
      = (Finset.range row.1).card := by
          refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
          · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact Finset.mem_range.mpr hq
          · intro _ _ _ _ h; exact Fin.ext h
          · intro a ha; rw [Finset.mem_range] at ha
            exact ⟨⟨a, lt_trans ha row.2⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ha, rfl⟩
    _ = row.1 := Finset.card_range _

private theorem outerCorner_cycle_pos_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {lam lam' : RectPartition n m} {t : ℕ} (ht : t < n + m)
    (hw_eq : partToWord lam' = (stepWord (by omega))^[t] (partToWord lam))
    {c d : ℕ}
    (hc_def : c = ((Finset.range t).filter
      (fun u ↦ (partToWord lam).1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = true)).card)
    (hd_def : d = ((Finset.range t).filter
      (fun u ↦ (partToWord lam).1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card)
    (hcd_sum : c + d = t) (hc_le_m : c ≤ m) (hd_le_n : d ≤ n)
    {β₀ β₁ : IsoRoot n m}
    {r₀ s₀ r₁ s₁ p₀ p₁ : ℕ}
    (hr0_def : r₀ = β₀.row.1) (hs0_def : s₀ = β₀.col.1)
    (hr1_def : r₁ = β₁.row.1) (hs1_def : s₁ = β₁.col.1)
    (hp0_def : p₀ = r₀ + s₀) (hp1_def : p₁ = r₁ + s₁)
    (hp₀ : p₀ + 1 < n + m) (hp₁ : p₁ + 1 < n + m)
    (hr₁_mod : r₁ = (r₀ + n - d) % n) (hs₁_mod : s₁ = (s₀ + m - c) % m)
    (hβ1_isPos : β₁.isPos = β₀.isPos)
    (hlam0_outer : β₀.isPos = true → lam.IsOuterCorner β₀.row β₀.col)
    (hlam0_inner : β₀.isPos = false → lam.IsInnerCorner β₀.row β₀.col)
    (hlam1_outer : β₁.isPos = true → lam'.IsOuterCorner β₁.row β₁.col)
    (hlam1_inner : β₁.isPos = false → lam'.IsInnerCorner β₁.row β₁.col)
    (hd_card : d = (Finset.univ.filter (fun q : Fin n ↦ (partDownPos lam q).1 < t)).card)
    (hpos_β0 : (partDownPos lam β₀.row).1 = r₀ + lam.parts β₀.row.rev)
    (hne_p1 : t ≠ p₀ + 1)
    (hne_p0 : β₀.isPos = true → t ≠ p₀) :
    p₁ = (p₀ + (n + m) - t) % (n + m) := by
  have : NeZero (n + m) := ⟨by omega⟩
  let w := partToWord lam
  have hc_eq : c = ((Finset.range t).filter
      (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = true)).card := hc_def
  have hd_eq : d = ((Finset.range t).filter
      (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card := hd_def
  let p₀' : ℕ := (p₀ + (n + m) - t) % (n + m)
  have hf_p1 : fCount β₁.isPos (partToWord lam') p₁ = r₁ := by
    have hp1' : p₁ = β₁.row.1 + β₁.col.1 := by rw [hp1_def, hr1_def, hs1_def]
    rw [hp1', hr1_def]
    refine fCount_exact β₁.isPos lam' β₁.row β₁.col ?_
    split_ifs with hb
    · exact hlam1_outer hb
    · exact hlam1_inner (Bool.eq_false_iff.mpr hb)
  have hf_p0 : fCount β₀.isPos w p₀ = r₀ := by
    have hp0' : p₀ = β₀.row.1 + β₀.col.1 := by rw [hp0_def, hr0_def, hs0_def]
    rw [hp0', hr0_def]
    refine fCount_exact β₀.isPos lam β₀.row β₀.col ?_
    split_ifs with hb
    · exact hlam0_outer hb
    · exact hlam0_inner (Bool.eq_false_iff.mpr hb)
  let L := if β₀.isPos then p₀ else p₀ + 1
  have hL_lt : L < n + m := by dsimp only [L]; split_ifs <;> omega
  have ht_ne_L : t ≠ L := by
    dsimp only [L]
    cases hb0 : β₀.isPos
    · exact hne_p1
    · exact hne_p0 hb0
  have hf_diff_eq : (fCount β₁.isPos (partToWord lam') p₁ : ℤ) -
      (fCount β₀.isPos (partToWord lam') p₀' : ℤ) = (p₁ : ℤ) - (p₀' : ℤ) := by
    rw [hf_p1]
    by_cases htL : t < L
    · have htp0 : t ≤ p₀ := by dsimp only [L] at htL; split_ifs at htL <;> omega
      have hp0'_eq : p₀' = p₀ - t := by
        dsimp only [p₀']
        have heq : p₀ + (n + m) - t = (p₀ - t) + (n + m) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hf_p0' : fCount β₀.isPos (partToWord lam') p₀' = r₀ - d := by
        have hL'_eq : (if β₀.isPos then p₀' else p₀' + 1) = L - t := by
          dsimp only [L]; rw [hp0'_eq]; split_ifs <;> omega
        dsimp only [fCount]
        rw [hL'_eq, hw_eq]
        simp only [stepWord_iterate]
        change ((Finset.range (L - t)).filter
          (fun u ↦ w.1 ⟨(u % (n + m) + t) % (n + m),
            Nat.mod_lt _ (by omega)⟩ = false)).card = r₀ - d
        have hbij : ((Finset.range (L - t)).filter
            (fun u ↦ w.1 ⟨(u % (n + m) + t) % (n + m),
              Nat.mod_lt _ (by omega)⟩ = false)).card +
            ((Finset.range t).filter
              (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card =
            ((Finset.range L).filter
              (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card := by
          rw [← Finset.card_image_of_injective
            ((Finset.range (L - t)).filter
              (fun u ↦ w.1 ⟨(u % (n + m) + t) % (n + m),
                Nat.mod_lt _ (by omega)⟩ = false))
            (fun (a b : ℕ) (h : a + t = b + t) ↦ by omega),
            ← Finset.card_union_of_disjoint]
          · congr 1
            ext v
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro (⟨u, ⟨hu, hw_u⟩, rfl⟩ | ⟨hv, hw_v⟩)
              · have hu_lt : u < n + m := by omega
                have hmod1 : (u % (n + m) + t) % (n + m) = (u + t) % (n + m) := by
                  rw [Nat.mod_eq_of_lt hu_lt]
                simp only [hmod1] at hw_u
                exact ⟨by omega, hw_u⟩
              · exact ⟨by omega, hw_v⟩
            · rintro ⟨hv, hw_v⟩
              by_cases hvt : v < t
              · exact Or.inr ⟨hvt, hw_v⟩
              · refine Or.inl ⟨v - t, ⟨by omega, ?_⟩, by omega⟩
                have hsub_lt : v - t < n + m := by omega
                rw [Nat.mod_eq_of_lt hsub_lt, Nat.sub_add_cancel (by omega)]
                exact hw_v
          · rw [Finset.disjoint_left]
            intro v hv1 hv2
            rcases Finset.mem_image.mp hv1 with ⟨u, hu, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hu hv2
            omega
        · have hd_eq' : ((Finset.range t).filter
              (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card = d := hd_eq.symm
          have hf0_eq : ((Finset.range L).filter
              (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card = r₀ := hf_p0
          omega
      have hd_le_r0 : d ≤ r₀ := by
        have := hf_p0'; dsimp only [fCount] at this
        have hsub : ((Finset.range t).filter
            (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)) ⊆
            ((Finset.range L).filter
              (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
          exact ⟨by omega, hu.2⟩
        have hle := Finset.card_le_card hsub
        have hf0_eq : ((Finset.range L).filter
            (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card = r₀ := hf_p0
        rw [← hd_eq] at hle; omega
      have hc_le_s0 : c ≤ s₀ := by
        have hsum_L := Finset.card_filter_add_card_filter_not
          (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)
          (s := Finset.range L)
        simp only [Finset.card_range, Bool.not_eq_true] at hsum_L
        have hf0_eq : ((Finset.range L).filter
            (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)).card = r₀ := hf_p0
        cases hb0 : β₀.isPos
        · have hL_eq : L = p₀ + 1 := by dsimp only [L]; rw [hb0]; simp
          have htp0' : t ≤ p₀ := by omega
          have hw_p0 : w.1 ⟨p₀ % (n + m), Nat.mod_lt p₀ (by omega)⟩ = true := by
            have hidx0 : (⟨p₀ % (n + m), Nat.mod_lt p₀ (by omega)⟩ : Fin (n + m)) =
                ⟨p₀, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hidx0]
            simp only [w, partToWord_def, decide_eq_true_eq]
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
            have hq_val : q.1 + lam.parts q.rev = p₀ := congrArg Fin.val hq
            have hpart0 : lam.parts β₀.row.rev = s₀ + 1 := by
              rw [hs0_def]; exact (hlam0_inner hb0).1
            by_cases hlt : q.1 < r₀
            · have hconj : (RectPartition.conjPart lam).parts β₀.col = n - r₀ := by
                rw [hr0_def]; exact (hlam0_inner hb0).2
              have hnot_lt : ¬ (β₀.col.1 < lam.parts q.rev) := by
                rw [RectPartition.lt_parts_iff_lt_conjPart]
                simp only [Fin.val_rev]; omega
              rw [← hs0_def] at hnot_lt
              omega
            · have hmono : partDownPos lam β₀.row ≤ partDownPos lam q :=
                (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
              simp only [Fin.le_def, hpos_β0] at hmono
              simp only [partDownPos_def] at hmono
              omega
          have hsub : insert p₀ ((Finset.range t).filter
              (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) ⊆
              ((Finset.range L).filter
                (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hv ⊢
            rcases hv with rfl | ⟨hvt, hw_v⟩
            · exact ⟨by omega, hw_p0⟩
            · exact ⟨by omega, hw_v⟩
          have hnot_mem : p₀ ∉ ((Finset.range t).filter
              (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_mem, ← hc_eq] at hle
          omega
        · have hL_eq : L = p₀ := by dsimp only [L]; rw [hb0]; simp
          have hsub : ((Finset.range t).filter
              (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) ⊆
              ((Finset.range L).filter
                (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
            exact ⟨by omega, hv.2⟩
          have hle := Finset.card_le_card hsub
          rw [← hc_eq] at hle
          omega
      have hs1_eq : s₁ = s₀ - c := by
        rw [hs₁_mod]
        have heq : s₀ + m - c = (s₀ - c) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hr1_eq : r₁ = r₀ - d := by
        rw [hr₁_mod]
        have heq : r₀ + n - d = (r₀ - d) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hd_sub : (r₀ - d : ℕ) + d = r₀ := Nat.sub_add_cancel hd_le_r0
      have hc_sub : (s₀ - c : ℕ) + c = s₀ := Nat.sub_add_cancel hc_le_s0
      have hp0_sub : (p₀ - t : ℕ) + t = p₀ := Nat.sub_add_cancel htp0
      rw [hf_p0', hp1_def, hp0'_eq, hp0_def, hs1_eq, hr1_eq]
      omega
    · have hLt : L < t := by omega
      have hp0'_eq : p₀' = p₀ + (n + m) - t := by
        dsimp only [p₀']
        apply Nat.mod_eq_of_lt
        dsimp only [L] at hLt
        split_ifs at hLt <;> omega
      have hf_p0' : fCount β₀.isPos (partToWord lam') p₀' = r₀ + n - d := by
        have hL'_eq : (if β₀.isPos then p₀' else p₀' + 1) = L + (n + m) - t := by
          dsimp only [L]; rw [hp0'_eq]; split_ifs <;> omega
        dsimp only [fCount]
        rw [hL'_eq, hw_eq]
        simp only [stepWord_iterate]
        have hsplit : (Finset.range (L + (n + m) - t)).filter
            (fun u ↦ w.1 ⟨(u % (n + m) + t) % (n + m),
              Nat.mod_lt _ (by omega)⟩ = false) =
            ((Finset.range (n + m - t)).filter
              (fun u ↦ w.1 ⟨(u + t) % (n + m), Nat.mod_lt _ (by omega)⟩ = false)) ∪
            ((Finset.range L).filter
              (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)).image
                (fun v ↦ v + (n + m) - t) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hu, hw_u⟩
            have hu_lt : u < n + m := by omega
            by_cases hu1 : u < n + m - t
            · refine Or.inl ⟨hu1, ?_⟩
              have hidx : (⟨(u % (n + m) + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
                  ⟨(u + t) % (n + m), Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (by rw [Nat.mod_eq_of_lt hu_lt])
              rw [hidx] at hw_u; exact hw_u
            · refine Or.inr ⟨u + t - (n + m), ⟨by omega, ?_⟩, by omega⟩
              have heq : u + t = (u + t - (n + m)) + (n + m) := by omega
              have hidx : (⟨(u % (n + m) + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
                  ⟨(u + t - (n + m)) % (n + m), Nat.mod_lt _ (by omega)⟩ := by
                ext
                dsimp only
                rw [Nat.mod_eq_of_lt hu_lt, heq, Nat.add_mod_right]
                simp
              rw [hidx] at hw_u; exact hw_u
          · rintro (⟨hu1, hw_u⟩ | ⟨v, ⟨hv, hw_v⟩, rfl⟩)
            · have hu_lt : u < n + m := by omega
              refine ⟨by omega, ?_⟩
              have hidx : (⟨(u % (n + m) + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
                  ⟨(u + t) % (n + m), Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (by rw [Nat.mod_eq_of_lt hu_lt])
              rw [hidx]; exact hw_u
            · have hu_lt : v + (n + m) - t < n + m := by omega
              refine ⟨by omega, ?_⟩
              have heq : v + (n + m) - t + t = v + (n + m) := by omega
              have hidx : (⟨((v + (n + m) - t) % (n + m) + t) % (n + m),
                  Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
                  ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ := by
                ext
                dsimp only
                rw [Nat.mod_eq_of_lt hu_lt, heq, Nat.add_mod_right]
              rw [hidx]; exact hw_v
        rw [hsplit, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
        · have htail_eq : ((Finset.range (n + m - t)).filter
              (fun u ↦ w.1 ⟨(u + t) % (n + m), Nat.mod_lt _ (by omega)⟩ = false)).card +
              ((Finset.range t).filter
                (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card = n := by
            have htot : ((Finset.range (n + m)).filter
                (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)).card = n := by
              have heq_down : (Finset.range (n + m)).filter
                  (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false) =
                  (downSet w).image (fun k ↦ k.1) := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, downSet_def,
                  Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hv, hw_v⟩
                  have hidx : (⟨v % (n + m), Nat.mod_lt v (by omega)⟩ : Fin (n + m)) = ⟨v, hv⟩ :=
                    Fin.ext (Nat.mod_eq_of_lt hv)
                  rw [hidx] at hw_v
                  exact ⟨⟨v, hv⟩, hw_v, rfl⟩
                · rintro ⟨k, hk, rfl⟩
                  have hidx : (⟨k.1 % (n + m), Nat.mod_lt k.1 (by omega)⟩ : Fin (n + m)) = k :=
                    Fin.ext (Nat.mod_eq_of_lt k.2)
                  rw [hidx]
                  exact ⟨k.2, hk⟩
              rw [heq_down, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext h)]
              exact card_downSet w
            conv_rhs => rw [← htot]
            rw [← Finset.card_image_of_injective
              ((Finset.range (n + m - t)).filter
                (fun u ↦ w.1 ⟨(u + t) % (n + m), Nat.mod_lt _ (by omega)⟩ = false))
              (fun (a b : ℕ) (h : a + t = b + t) ↦ by omega),
              ← Finset.card_union_of_disjoint]
            · congr 1
              ext v
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
              constructor
              · rintro (⟨u, ⟨hu, hw_u⟩, rfl⟩ | ⟨hv, hw_v⟩)
                · exact ⟨by omega, hw_u⟩
                · exact ⟨by omega, hw_v⟩
              · rintro ⟨hv, hw_v⟩
                by_cases hvt : v < t
                · exact Or.inr ⟨hvt, hw_v⟩
                · refine Or.inl ⟨v - t, ⟨by omega, ?_⟩, by omega⟩
                  have heq : v - t + t = v := by omega
                  have hidx : (⟨(v - t + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
                      ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ := Fin.ext (by rw [heq])
                  rw [hidx]; exact hw_v
            · rw [Finset.disjoint_left]
              intro v hv1 hv2
              rcases Finset.mem_image.mp hv1 with ⟨u, hu, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_range] at hu hv2
              omega
          · have hf0_eq : ((Finset.range L).filter
                (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)).card = r₀ := hf_p0
            omega
        · rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu2 with ⟨v, hv, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hu1 hv
          omega
      have hc_ge_s0 : s₀ + 1 ≤ c := by
        have ht_ge : L + 1 ≤ t := by omega
        have hf0_eq : ((Finset.range L).filter
            (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)).card = r₀ := hf_p0
        have hsum_L := Finset.card_filter_add_card_filter_not
          (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)
          (s := Finset.range L)
        simp only [Finset.card_range, Bool.not_eq_true] at hsum_L
        cases hb0 : β₀.isPos
        · have hL_eq : L = p₀ + 1 := by dsimp only [L]; rw [hb0]; simp
          have hsub : ((Finset.range L).filter
              (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) ⊆
              ((Finset.range t).filter
                (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) := by
            intro v hv; simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
            exact ⟨by omega, hv.2⟩
          have hle := Finset.card_le_card hsub
          rw [← hc_eq] at hle
          omega
        · have hL_eq : L = p₀ := by dsimp only [L]; rw [hb0]; simp
          have hge_p2 : p₀ + 2 ≤ t := by omega
          have hw_p1 : w.1 ⟨(p₀ + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ = true := by
            have hidx1 : (⟨(p₀ + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
                ⟨p₀ + 1, hp₀⟩ := Fin.ext (Nat.mod_eq_of_lt hp₀)
            rw [hidx1]
            simp only [w, partToWord_def, decide_eq_true_eq]
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
            have hq_val : q.1 + lam.parts q.rev = p₀ + 1 := congrArg Fin.val hq
            by_cases hlt : q.1 < r₀
            · have hrev_gt : β₀.row.rev ≤ q.rev := by
                simp only [Fin.le_def, Fin.val_rev]; omega
              have hanti := lam.antitone hrev_gt
              have hp0 := (hlam0_outer hb0).1
              rw [← hs0_def] at hp0
              omega
            · have hne : q.1 ≠ r₀ := by
                intro heq
                have hqrev : q.rev = β₀.row.rev := by ext; simp [Fin.val_rev, heq, ← hr0_def]
                have hp0 := (hlam0_outer hb0).1
                rw [← hs0_def] at hp0
                rw [hqrev, hp0] at hq_val
                omega
              have hrev_lt : q.rev.1 < (RectPartition.conjPart lam).parts β₀.col := by
                rw [(hlam0_outer hb0).2, Fin.val_rev]; omega
              have hpart_gt : s₀ < lam.parts q.rev := by
                rw [hs0_def]
                exact (RectPartition.lt_parts_iff_lt_conjPart lam q.rev β₀.col).mpr hrev_lt
              omega
          have hsub : insert (p₀ + 1) ((Finset.range L).filter
              (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) ⊆
              ((Finset.range t).filter
                (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hv ⊢
            rcases hv with rfl | ⟨hvL, hw_v⟩
            · exact ⟨by omega, hw_p1⟩
            · exact ⟨by omega, hw_v⟩
          have hnot_mem : p₀ + 1 ∉ ((Finset.range L).filter
              (fun v ↦ w.1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = true)) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hcard_ins := Finset.card_insert_of_notMem hnot_mem
          have hle := Finset.card_le_card hsub
          rw [hcard_ins, ← hc_eq] at hle
          omega
      have hs1_eq : s₁ = s₀ + m - c := by
        rw [hs₁_mod]; exact Nat.mod_eq_of_lt (by omega)
      have hd_sub : (r₀ + n - d : ℕ) + d = r₀ + n := Nat.sub_add_cancel (by omega)
      have hc_sub : (s₀ + m - c : ℕ) + c = s₀ + m := Nat.sub_add_cancel (by omega)
      have hp0'_sub' : (r₀ + s₀ + (n + m) - t : ℕ) + t = r₀ + s₀ + (n + m) :=
        Nat.sub_add_cancel (by omega)
      rw [hf_p0', hp1_def, hp0'_eq, hp0_def, hs1_eq]
      by_cases hdr : d ≤ r₀
      · have hr1_eq : r₁ = r₀ - d := by
          rw [hr₁_mod]
          have heq : r₀ + n - d = (r₀ - d) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hr1_sub : (r₀ - d : ℕ) + d = r₀ := Nat.sub_add_cancel hdr
        rw [hr1_eq]; omega
      · have hr1_eq : r₁ = r₀ + n - d := by
          rw [hr₁_mod]; exact Nat.mod_eq_of_lt (by omega)
        rw [hr1_eq]; omega
  have hw'_p1 : (if β₁.isPos then
      (partToWord lam').1 ⟨p₁ + 1, hp₁⟩ = true else
      (partToWord lam').1 ⟨p₁, by omega⟩ = true) := by
    cases hb1 : β₁.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [partToWord_def, decide_eq_true_eq]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
      have hq_val : q.1 + lam'.parts q.rev = p₁ := congrArg Fin.val hq
      have hpart1 : lam'.parts β₁.row.rev = s₁ + 1 := by
        rw [hs1_def]; exact (hlam1_inner hb1).1
      have hpos_β1 : (partDownPos lam' β₁.row).1 = p₁ + 1 := by
        simp only [partDownPos_def]; rw [← hr1_def, hpart1, hp1_def]; omega
      by_cases hlt : q.1 < r₁
      · have hconj : (RectPartition.conjPart lam').parts β₁.col = n - r₁ := by
          rw [hr1_def]; exact (hlam1_inner hb1).2
        have hnot_lt : ¬ (β₁.col.1 < lam'.parts q.rev) := by
          rw [RectPartition.lt_parts_iff_lt_conjPart]
          simp only [Fin.val_rev]; omega
        rw [← hs1_def] at hnot_lt
        omega
      · have hmono : partDownPos lam' β₁.row ≤ partDownPos lam' q :=
          (partDownPos_strictMono lam').monotone (by simp only [Fin.le_def, ← hr1_def]; omega)
        simp only [Fin.le_def, hpos_β1] at hmono
        simp only [partDownPos_def] at hmono
        omega
    · simp only [↓reduceIte]
      simp only [partToWord_def, decide_eq_true_eq]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
      have hq_val : q.1 + lam'.parts q.rev = p₁ + 1 := congrArg Fin.val hq
      have hpart1 : lam'.parts β₁.row.rev = s₁ := by
        rw [hs1_def]; exact (hlam1_outer hb1).1
      by_cases hlt : q.1 < r₁
      · have hrev_gt : β₁.row.rev ≤ q.rev := by
          simp only [Fin.le_def, Fin.val_rev, ← hr1_def]; omega
        have hanti := lam'.antitone hrev_gt
        omega
      · have hne : q.1 ≠ r₁ := by
          intro heq
          have hqrev : q.rev = β₁.row.rev := by ext; simp [Fin.val_rev, heq, ← hr1_def]
          rw [hqrev, hpart1] at hq_val
          omega
        have hrev_lt : q.rev.1 < (RectPartition.conjPart lam').parts β₁.col := by
          rw [(hlam1_outer hb1).2, Fin.val_rev, ← hr1_def]; omega
        have hpart_gt : s₁ < lam'.parts q.rev := by
          rw [hs1_def]
          exact (RectPartition.lt_parts_iff_lt_conjPart lam' q.rev β₁.col).mpr hrev_lt
        omega
  have hp0'_lt : p₀' + 1 < n + m := by
    dsimp only [p₀']
    by_cases htp0 : t ≤ p₀
    · have heq : p₀ + (n + m) - t = (p₀ - t) + (n + m) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hp0'_lt_nm : p₀' < n + m := Nat.mod_lt _ (by omega)
  have hp0'_sub : p₀' + t = p₀ ∨ p₀' + t = p₀ + (n + m) := by
    dsimp only [p₀']
    by_cases htp0 : t ≤ p₀
    · left
      have heq : p₀ + (n + m) - t = (p₀ - t) + (n + m) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · right
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hw'_p0' : (if β₀.isPos then
      (partToWord lam').1 ⟨p₀' + 1, hp0'_lt⟩ = true else
      (partToWord lam').1 ⟨p₀', hp0'_lt_nm⟩ = true) := by
    have hshift : ∀ (u : ℕ) (hu : u < n + m),
        (partToWord lam').1 ⟨u, hu⟩ = w.1 ⟨(u + t) % (n + m), Nat.mod_lt _ (by omega)⟩ := by
      intro u hu
      rw [hw_eq, stepWord_iterate]
    have hmod0 : (p₀' + t) % (n + m) = p₀ := by
      rcases hp0'_sub with h1 | h2
      · rw [h1, Nat.mod_eq_of_lt (by omega)]
      · rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod1 : (p₀' + 1 + t) % (n + m) = p₀ + 1 := by
      have heq : p₀' + 1 + t = (p₀' + t) + 1 := by ring
      rw [heq, Nat.add_mod, hmod0, Nat.mod_eq_of_lt (by omega : 1 < n + m),
        Nat.mod_eq_of_lt hp₀]
    cases hb0 : β₀.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hshift p₀' hp0'_lt_nm]
      have hidx : (⟨(p₀' + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
          ⟨p₀, by omega⟩ := Fin.ext hmod0
      rw [hidx]
      simp only [w, partToWord_def, decide_eq_true_eq]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
      have hq_val : q.1 + lam.parts q.rev = p₀ := congrArg Fin.val hq
      have hpart0 : lam.parts β₀.row.rev = s₀ + 1 := by
        rw [hs0_def]; exact (hlam0_inner hb0).1
      by_cases hlt : q.1 < r₀
      · have hconj : (RectPartition.conjPart lam).parts β₀.col = n - r₀ := by
          rw [hr0_def]; exact (hlam0_inner hb0).2
        have hnot_lt : ¬ (β₀.col.1 < lam.parts q.rev) := by
          rw [RectPartition.lt_parts_iff_lt_conjPart]
          simp only [Fin.val_rev]; omega
        rw [← hs0_def] at hnot_lt
        omega
      · have hmono : partDownPos lam β₀.row ≤ partDownPos lam q :=
          (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
        simp only [Fin.le_def, hpos_β0] at hmono
        simp only [partDownPos_def] at hmono
        omega
    · simp only [↓reduceIte]
      rw [hshift (p₀' + 1) hp0'_lt]
      have hidx : (⟨(p₀' + 1 + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
          ⟨p₀ + 1, hp₀⟩ := Fin.ext hmod1
      rw [hidx]
      simp only [w, partToWord_def, decide_eq_true_eq]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
      have hq_val : q.1 + lam.parts q.rev = p₀ + 1 := congrArg Fin.val hq
      have hpart0 : lam.parts β₀.row.rev = s₀ := by
        rw [hs0_def]; exact (hlam0_outer hb0).1
      by_cases hlt : q.1 < r₀
      · have hrev_gt : β₀.row.rev ≤ q.rev := by
          simp only [Fin.le_def, Fin.val_rev]; omega
        have hanti := lam.antitone hrev_gt
        omega
      · have hne : q.1 ≠ r₀ := by
          intro heq
          have hqrev : q.rev = β₀.row.rev := by ext; simp [Fin.val_rev, heq, ← hr0_def]
          rw [hqrev, hpart0] at hq_val
          omega
        have hrev_lt : q.rev.1 < (RectPartition.conjPart lam).parts β₀.col := by
          rw [(hlam0_outer hb0).2, Fin.val_rev]; omega
        have hpart_gt : s₀ < lam.parts q.rev := by
          rw [hs0_def]
          exact (RectPartition.lt_parts_iff_lt_conjPart lam q.rev β₀.col).mpr hrev_lt
        omega
  have hw'_p0'_zero : β₀.isPos = true → (partToWord lam').1 ⟨p₀', hp0'_lt_nm⟩ = false := by
    intro hb0
    have hshift : (partToWord lam').1 ⟨p₀', hp0'_lt_nm⟩ =
        w.1 ⟨(p₀' + t) % (n + m), Nat.mod_lt _ (by omega)⟩ := by
      rw [hw_eq, stepWord_iterate]
    have hmod0 : (p₀' + t) % (n + m) = p₀ := by
      rcases hp0'_sub with h1 | h2
      · rw [h1, Nat.mod_eq_of_lt (by omega)]
      · rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hshift]
    have hidx : (⟨(p₀' + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
        ⟨p₀, by omega⟩ := Fin.ext hmod0
    rw [hidx]
    simp only [w, partToWord_def, decide_eq_false_iff_not]
    intro hnot
    apply hnot
    refine Finset.mem_image.mpr ⟨β₀.row, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    rw [hpos_β0, (hlam0_outer hb0).1, ← hs0_def]
    exact hp0_def.symm
  have hw'_p1_zero : β₁.isPos = true → (partToWord lam').1 ⟨p₁, by omega⟩ = false := by
    intro hb1
    simp only [partToWord_def, decide_eq_false_iff_not]
    intro hnot
    apply hnot
    refine Finset.mem_image.mpr ⟨β₁.row, Finset.mem_univ _, ?_⟩
    ext
    simp only [partDownPos_def]
    rw [← hr1_def, (hlam1_outer hb1).1, ← hs1_def]
    exact hp1_def.symm
  have hall_false_ico : ∀ (a b : ℕ), a < b → b < n + m →
      fCount β₀.isPos (partToWord lam') b - fCount β₀.isPos (partToWord lam') a = b - a →
      ∀ u, (if β₀.isPos then a else a + 1) ≤ u → u < (if β₀.isPos then b else b + 1) →
        (partToWord lam').1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false := by
    intro a b hab hb hdiff u hau hub
    let La := if β₀.isPos then a else a + 1
    let Lb := if β₀.isPos then b else b + 1
    have hLa_lt_Lb : La < Lb := by dsimp only [La, Lb]; split_ifs <;> omega
    have hLb_sub_La : Lb - La = b - a := by dsimp only [La, Lb]; split_ifs <;> omega
    have hIco_eq : (Finset.Ico La Lb).filter
        (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false) =
        Finset.Ico La Lb := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      have hdisj : Disjoint
          ((Finset.range La).filter
            (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false))
          ((Finset.Ico La Lb).filter
            (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hv1 hv2
        omega
      have hunion : ((Finset.range La).filter
          (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)) ∪
          ((Finset.Ico La Lb).filter
            (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)) =
          ((Finset.range Lb).filter
            (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro (⟨hv, hw_v⟩ | ⟨⟨_, hv⟩, hw_v⟩) <;> exact ⟨by omega, hw_v⟩
        · rintro ⟨hv, hw_v⟩
          by_cases hvLa : v < La
          · exact Or.inl ⟨hvLa, hw_v⟩
          · exact Or.inr ⟨⟨by omega, hv⟩, hw_v⟩
      have hcard_u := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hcard_u
      have hdiff' :
          ((Finset.range Lb).filter
            (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)).card -
          ((Finset.range La).filter
            (fun v ↦ (partToWord lam').1 ⟨v % (n + m), Nat.mod_lt v (by omega)⟩ = false)).card =
          Lb - La := by
        dsimp only [La, Lb, fCount] at hdiff ⊢
        omega
      have hcard_ico : (Finset.Ico La Lb).card = Lb - La := by simp
      omega
    have hu_mem : u ∈ Finset.Ico La Lb := Finset.mem_Ico.mpr ⟨hau, hub⟩
    rw [← hIco_eq] at hu_mem
    exact (Finset.mem_filter.mp hu_mem).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hf_eq : fCount β₀.isPos (partToWord lam') p₀' - fCount β₀.isPos (partToWord lam') p₁ =
        p₀' - p₁ := by
      rw [← hβ1_isPos] at hf_diff_eq ⊢
      omega
    cases hb0 : β₀.isPos
    · have h_p0'_false : (partToWord lam').1 ⟨p₀', hp0'_lt_nm⟩ = false := by
        have h1 := hall_false_ico p₁ p₀' hlt hp0'_lt_nm hf_eq p₀'
          (by simp [hb0]; omega) (by simp [hb0])
        have hmod : p₀' % (n + m) = p₀' := Nat.mod_eq_of_lt hp0'_lt_nm
        simpa [hmod] using h1
      rw [hb0] at hw'_p0'
      simp only [Bool.false_eq_true, ↓reduceIte] at hw'_p0'
      rw [hw'_p0'] at h_p0'_false
      cases h_p0'_false
    · have hb1 : β₁.isPos = true := by rw [hβ1_isPos, hb0]
      rw [hb1] at hw'_p1
      simp only [↓reduceIte] at hw'_p1
      by_cases hadj : p₁ + 1 = p₀'
      · have hz := hw'_p0'_zero hb0
        have hidx : (⟨p₁ + 1, hp₁⟩ : Fin (n + m)) = ⟨p₀', hp0'_lt_nm⟩ := Fin.ext hadj
        rw [hidx, hz] at hw'_p1
        cases hw'_p1
      · have h_p1_false : (partToWord lam').1 ⟨p₁ + 1, hp₁⟩ = false := by
          have h1 := hall_false_ico p₁ p₀' hlt hp0'_lt_nm hf_eq (p₁ + 1)
            (by simp [hb0]) (by simp [hb0]; omega)
          have hmod : (p₁ + 1) % (n + m) = p₁ + 1 := Nat.mod_eq_of_lt hp₁
          have hidx : (⟨(p₁ + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
              ⟨p₁ + 1, hp₁⟩ := Fin.ext hmod
          rw [hidx] at h1; exact h1
        rw [hw'_p1] at h_p1_false
        cases h_p1_false
  · have hf_eq : fCount β₀.isPos (partToWord lam') p₁ - fCount β₀.isPos (partToWord lam') p₀' =
        p₁ - p₀' := by
      rw [← hβ1_isPos] at hf_diff_eq ⊢
      omega
    cases hb0 : β₀.isPos
    · have h_p1_false : (partToWord lam').1 ⟨p₁, by omega⟩ = false := by
        have h1 := hall_false_ico p₀' p₁ hgt (by omega) hf_eq p₁
          (by simp [hb0]; omega) (by simp [hb0])
        have hmod : p₁ % (n + m) = p₁ := Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨p₁ % (n + m), Nat.mod_lt p₁ (by omega)⟩ : Fin (n + m)) =
            ⟨p₁, by omega⟩ := Fin.ext hmod
        rw [hidx] at h1; exact h1
      have hb1 : β₁.isPos = false := by rw [hβ1_isPos, hb0]
      rw [hb1] at hw'_p1
      simp only [Bool.false_eq_true, ↓reduceIte] at hw'_p1
      rw [hw'_p1] at h_p1_false
      cases h_p1_false
    · have hb1 : β₁.isPos = true := by rw [hβ1_isPos, hb0]
      rw [hb0] at hw'_p0'
      simp only [↓reduceIte] at hw'_p0'
      by_cases hadj : p₀' + 1 = p₁
      · have hz := hw'_p1_zero hb1
        have hidx : (⟨p₀' + 1, hp0'_lt⟩ : Fin (n + m)) = ⟨p₁, by omega⟩ := Fin.ext hadj
        rw [hidx, hz] at hw'_p0'
        cases hw'_p0'
      · have h_p0'_false : (partToWord lam').1 ⟨p₀' + 1, hp0'_lt⟩ = false := by
          have h1 := hall_false_ico p₀' p₁ hgt (by omega) hf_eq (p₀' + 1)
            (by simp only [hb0, ↓reduceIte]; exact Nat.le_succ p₀')
            (by simp only [hb0, ↓reduceIte]; exact Nat.lt_of_le_of_ne hgt hadj)
          have hmod : (p₀' + 1) % (n + m) = p₀' + 1 := Nat.mod_eq_of_lt hp0'_lt
          have hidx : (⟨(p₀' + 1) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
              ⟨p₀' + 1, hp0'_lt⟩ := Fin.ext hmod
          rw [hidx] at h1; exact h1
        rw [hw'_p0'] at h_p0'_false
        cases h_p0'_false

/-- When `0 < n`, `0 < m`, and `Nat.Coprime n m`, `cornerStep` preserves `PartIntRel hn hm`
across equivalent representatives `(lam, i * n + j * m)` and `(lam', i' * n + j' * m)` lying
in the rotated corner domains `cornerDomain (rotRoot hn hm i j r)` and
`cornerDomain (rotRoot hn hm i' j' r)`. -/
theorem outerCorner_cycle_compat {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m)
    {lam lam' : RectPartition n m} {i j i' j' : ℤ} {r : IsoRoot n m}
    (hrel : PartIntRel hn hm (lam, i * n + j * m) (lam', i' * n + j' * m))
    (hlam : lam ∈ cornerDomain (rotRoot hn hm i j r))
    (hlam' : lam' ∈ cornerDomain (rotRoot hn hm i' j' r)) :
    PartIntRel hn hm
      (cornerStep (rotRoot hn hm i j r) lam, i * n + j * m)
      (cornerStep (rotRoot hn hm i' j' r) lam', i' * n + j' * m) := by
  obtain ⟨t, ht, hiter⟩ := (partIntRel_iff hn hm _ _ _ _).mp hrel
  rw [stepWordNum_iterate] at hiter
  obtain ⟨hw_eq, hk_eq⟩ := Prod.mk.inj hiter
  let w := partToWord lam
  let c : ℕ := ((Finset.range t).filter
    (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = true)).card
  let d : ℕ := ((Finset.range t).filter
    (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)).card
  have hcd_sum : c + d = t := by
    have hunion :
        (Finset.range t).filter (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = true) ∪
        (Finset.range t).filter (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false) =
        Finset.range t := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        by_cases hval : w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = true
        · exact Or.inl ⟨hu, hval⟩
        · exact Or.inr ⟨hu, Bool.eq_false_iff.mpr hval⟩
    have hdisj : Disjoint
        ((Finset.range t).filter (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = true))
        ((Finset.range t).filter (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      rw [hv1] at hv2
      cases hv2
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_range] at hcard
    exact hcard.symm
  have hc_le_m : c ≤ m := by
    calc
      c ≤ (Finset.univ.filter (fun idx : Fin (n + m) ↦ w.1 idx = true)).card := by
          refine Finset.card_le_card_of_injOn
            (fun u ↦ ⟨u % (n + m), Nat.mod_lt u (by omega)⟩) ?_ ?_
          · intro u hu
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
          · intro u₁ hu₁ u₂ hu₂ h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
            have hval := congrArg Fin.val h
            dsimp only at hval
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            exact hval
      _ = m := w.2
  have hd_le_n : d ≤ n := by
    calc
      d ≤ (downSet w).card := by
          refine Finset.card_le_card_of_injOn
            (fun u ↦ ⟨u % (n + m), Nat.mod_lt u (by omega)⟩) ?_ ?_
          · intro u hu
            simp only [downSet_def]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2⟩
          · intro u₁ hu₁ u₂ hu₂ h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
            have hval := congrArg Fin.val h
            dsimp only at hval
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            exact hval
      _ = n := card_downSet w
  have hk_rot : i' * (n : ℤ) + j' * (m : ℤ) = (i + c) * (n : ℤ) + (j - d) * (m : ℤ) := by
    rw [hk_eq]
    simp only [rotNum_def, c, d, w]
    ring
  have hbez : ((i + c) - i') * (n : ℤ) = (j' - (j - d)) * (m : ℤ) := by linarith
  obtain ⟨q₁, hq₁⟩ : (m : ℤ) ∣ (i + c) - i' :=
    (Nat.isCoprime_iff_coprime.mpr hcop.symm).dvd_of_dvd_mul_right ⟨j' - (j - d), by linarith⟩
  obtain ⟨q₂, hq₂⟩ : (n : ℤ) ∣ j' - (j - d) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right ⟨(i + c) - i', by linarith⟩
  have heta_pow : ∀ (q : ℤ) (x : IsoRoot n m), (etaRootPerm (n := n) hm ^ (q * m)) x = x := by
    intro q
    rw [mul_comm, zpow_mul]
    have hm_pow : (etaRootPerm (n := n) hm ^ (m : ℤ)) = 1 := by
      rw [zpow_natCast]
      refine Equiv.Perm.ext fun y ↦ ?_
      have hpos : ∀ (k : ℕ) (z : IsoRoot n m),
          ((etaRootPerm (n := n) hm ^ k) z).isPos = z.isPos := by
        intro k; induction k with
        | zero => intro z; rfl
        | succ k ih => intro z; rw [pow_succ, Equiv.Perm.mul_apply, ih]; rfl
      have hrow : ∀ (k : ℕ) (z : IsoRoot n m),
          ((etaRootPerm (n := n) hm ^ k) z).row = z.row := by
        intro k; induction k with
        | zero => intro z; rfl
        | succ k ih => intro z; rw [pow_succ, Equiv.Perm.mul_apply, ih]; rfl
      have hcol : ∀ (k : ℕ) (z : IsoRoot n m),
          ((etaRootPerm (n := n) hm ^ k) z).col.1 = (z.col.1 + k * (m - 1)) % m := by
        intro k; induction k with
        | zero => intro z; simp [Nat.mod_eq_of_lt z.col.2]
        | succ k ih =>
          intro z
          rw [pow_succ, Equiv.Perm.mul_apply, ih]
          have hstep : ∀ u : IsoRoot n m,
              (etaRootPerm (n := n) hm u).col.1 = (u.col.1 + m - 1) % m := fun u ↦ rfl
          rw [hstep]
          have h1 : (z.col.1 + m - 1) % m + k * (m - 1) =
              (z.col.1 + (m - 1)) % m + k * (m - 1) := by
            congr 1; congr 1; have := hm; omega
          have hsub : z.col.1 + (k + 1) * (m - 1) = z.col.1 + (m - 1) + k * (m - 1) := by ring
          rw [h1, Nat.add_mod ((z.col.1 + (m - 1)) % m) (k * (m - 1)) m, Nat.mod_mod,
            ← Nat.add_mod (z.col.1 + (m - 1)) (k * (m - 1)) m, ← hsub]
      ext
      · exact hpos m y
      · exact congrArg Fin.val (hrow m y)
      · have h0 := hcol m y
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.col.2] at h0
        exact h0
    rw [hm_pow, one_zpow]
    intro x
    rfl
  have hnu_pow : ∀ (q : ℤ) (x : IsoRoot n m), (nuRootPerm (m := m) hn ^ (q * n)) x = x := by
    intro q
    rw [mul_comm, zpow_mul]
    have hn_pow : (nuRootPerm (m := m) hn ^ (n : ℤ)) = 1 := by
      rw [zpow_natCast]
      refine Equiv.Perm.ext fun y ↦ ?_
      have hpos : ∀ (k : ℕ) (z : IsoRoot n m),
          ((nuRootPerm (m := m) hn ^ k) z).isPos = z.isPos := by
        intro k; induction k with
        | zero => intro z; rfl
        | succ k ih => intro z; rw [pow_succ, Equiv.Perm.mul_apply, ih]; rfl
      have hrow : ∀ (k : ℕ) (z : IsoRoot n m),
          ((nuRootPerm (m := m) hn ^ k) z).row.1 = (z.row.1 + k) % n := by
        intro k; induction k with
        | zero => intro z; simp [Nat.mod_eq_of_lt z.row.2]
        | succ k ih =>
          intro z
          rw [pow_succ, Equiv.Perm.mul_apply, ih]
          have hstep : ∀ u : IsoRoot n m,
              (nuRootPerm (m := m) hn u).row.1 = (u.row.1 + 1) % n := fun _ ↦ rfl
          rw [hstep, Nat.add_mod ((z.row.1 + 1) % n) k n, Nat.mod_mod, ← Nat.add_mod]
          congr 1; ring
      have hcol : ∀ (k : ℕ) (z : IsoRoot n m),
          ((nuRootPerm (m := m) hn ^ k) z).col = z.col := by
        intro k; induction k with
        | zero => intro z; rfl
        | succ k ih => intro z; rw [pow_succ, Equiv.Perm.mul_apply, ih]; rfl
      ext
      · exact hpos n y
      · have h0 := hrow n y
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt y.row.2] at h0
        exact h0
      · exact congrArg Fin.val (hcol n y)
    rw [hn_pow, one_zpow]
    intro x
    rfl
  let β₀ := rotRoot hn hm i j r
  let β₁ := rotRoot hn hm i' j' r
  have hβ0_r : β₀.row.1 < n := β₀.row.2
  have hβ0_c : β₀.col.1 < m := β₀.col.2
  have hβ1_r : β₁.row.1 < n := β₁.row.2
  have hβ1_c : β₁.col.1 < m := β₁.col.2
  have hβ₁_eq : β₁ = rotRoot hn hm (i + c) (j - d) r := by
    have hi_eq : (i + c : ℤ) = q₁ * m + i' := by linarith
    have hj_eq : (j - d : ℤ) = (-q₂) * n + j' := by linarith
    simp only [β₁, rotRoot_def, hi_eq, hj_eq, zpow_add, Equiv.Perm.mul_apply, heta_pow, hnu_pow]
  have hβ₁_row : β₁.row.1 = (β₀.row.1 + n - d) % n := by
    rw [hβ₁_eq]
    have hnu_shift : ∀ (k : ℕ) (hk : k ≤ n) (x : IsoRoot n m),
        ((nuRootPerm (m := m) hn ^ (-(k : ℤ))) x).row.1 = (x.row.1 + n - k) % n := by
      intro k
      induction k with
      | zero => intro _ x; simp [Nat.mod_eq_of_lt x.row.2]
      | succ k ih =>
        intro hk x
        have heq : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) := by push_cast; ring
        rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih (by omega)]
        have hstep : ∀ u : IsoRoot n m,
            ((nuRootPerm (m := m) hn)⁻¹ u).row.1 = (u.row.1 + n - 1) % n := fun _ ↦ rfl
        rw [hstep]
        have hx := x.row.2
        have h1 : (x.row.1 + n - 1) % n + n - k = (x.row.1 + n - 1) % n + (n - k) := by
          have := hn; omega
        have h2 : (x.row.1 + n - 1) + (n - k) = (x.row.1 + n - (k + 1)) + n := by omega
        conv_lhs =>
          rw [h1, Nat.add_mod ((x.row.1 + n - 1) % n) (n - k) n, Nat.mod_mod,
            ← Nat.add_mod, h2, Nat.add_mod_right]
    have heta_row : ∀ (k : ℤ) (x : IsoRoot n m),
        ((etaRootPerm (n := n) hm ^ k) x).row = x.row := by
      intro k
      induction k using Int.induction_on with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]; rfl
      | pred k ih =>
        intro x; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]; rfl
    have hnu_add : ∀ (a b : ℤ) (x : IsoRoot n m),
        ((nuRootPerm (m := m) hn ^ (a + b)) x) =
          (nuRootPerm (m := m) hn ^ a) ((nuRootPerm (m := m) hn ^ b) x) := by
      intro a b x
      rw [zpow_add, Equiv.Perm.mul_apply]
    have hj_sub : j - (d : ℤ) = -(d : ℤ) + j := sub_eq_add_neg j (d : ℤ) |>.trans (add_comm _ _)
    simp only [β₀, rotRoot_def]
    rw [heta_row, heta_row, hj_sub, hnu_add, hnu_shift d hd_le_n]
  have hβ₁_col : β₁.col.1 = (β₀.col.1 + m - c) % m := by
    rw [hβ₁_eq]
    have heta_shift : ∀ (k : ℕ) (hk : k ≤ m) (x : IsoRoot n m),
        ((etaRootPerm (n := n) hm ^ (k : ℤ)) x).col.1 = (x.col.1 + m - k) % m := by
      intro k
      induction k with
      | zero => intro _ x; simp [Nat.mod_eq_of_lt x.col.2]
      | succ k ih =>
        intro hk x
        rw [Nat.cast_add, Nat.cast_one, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih (by omega)]
        have hstep : ∀ u : IsoRoot n m,
            (etaRootPerm (n := n) hm u).col.1 = (u.col.1 + m - 1) % m := fun u ↦ rfl
        rw [hstep]
        have hx := x.col.2
        have h1 : (x.col.1 + m - 1) % m + m - k = (x.col.1 + m - 1) % m + (m - k) := by
          have := hm; omega
        have h2 : (x.col.1 + m - 1) + (m - k) = (x.col.1 + m - (k + 1)) + m := by omega
        conv_lhs =>
          rw [h1, Nat.add_mod ((x.col.1 + m - 1) % m) (m - k) m, Nat.mod_mod,
            ← Nat.add_mod, h2, Nat.add_mod_right]
    have heta_add : ∀ (a b : ℤ) (x : IsoRoot n m),
        ((etaRootPerm (n := n) hm ^ (a + b)) x) =
          (etaRootPerm (n := n) hm ^ a) ((etaRootPerm (n := n) hm ^ b) x) := by
      intro a b x
      rw [zpow_add, Equiv.Perm.mul_apply]
    have heta_nu_col : ∀ (a b : ℤ) (x : IsoRoot n m),
        ((etaRootPerm hm ^ a) ((nuRootPerm hn ^ b) x)).col =
          ((etaRootPerm hm ^ a) x).col := by
      intro a b
      have hnu_col0 : ∀ (x : IsoRoot n m), ((nuRootPerm hn ^ b) x).col = x.col := by
        induction b using Int.induction_on with
        | zero => intro x; rfl
        | succ k ih => intro x; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]; rfl
        | pred k ih =>
          intro x; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]; rfl
      induction a using Int.induction_on with
      | zero => intro x; exact hnu_col0 x
      | succ k ih =>
        intro x
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have hstep : ∀ u : IsoRoot n m,
            (etaRootPerm hm u).col = etaIdxInv hm u.col := fun _ ↦ rfl
        rw [hstep, hstep]
        exact congrArg (etaIdxInv hm) (ih x)
      | pred k ih =>
        intro x
        have heq : -(k : ℤ) - 1 = (-1) + -(k : ℤ) := by ring
        rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have hstep : ∀ u : IsoRoot n m,
            ((etaRootPerm hm)⁻¹ u).col = etaIdx hm u.col := fun _ ↦ rfl
        rw [hstep, hstep]
        exact congrArg (etaIdx hm) (ih x)
    have hi_add : (i + (c : ℤ)) = (c : ℤ) + i := add_comm i (c : ℤ)
    simp only [β₀, rotRoot_def]
    rw [hi_add, heta_add, heta_shift c hc_le_m, heta_nu_col, heta_nu_col]
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨r₀, hr0_def⟩ : ∃ r₀, r₀ = β₀.row.1 := ⟨_, rfl⟩
  obtain ⟨s₀, hs0_def⟩ : ∃ s₀, s₀ = β₀.col.1 := ⟨_, rfl⟩
  obtain ⟨r₁, hr1_def⟩ : ∃ r₁, r₁ = β₁.row.1 := ⟨_, rfl⟩
  obtain ⟨s₁, hs1_def⟩ : ∃ s₁, s₁ = β₁.col.1 := ⟨_, rfl⟩
  obtain ⟨p₀, hp0_def⟩ : ∃ p₀, p₀ = r₀ + s₀ := ⟨_, rfl⟩
  obtain ⟨p₁, hp1_def⟩ : ∃ p₁, p₁ = r₁ + s₁ := ⟨_, rfl⟩
  have hr₀_lt : r₀ < n := hr0_def ▸ β₀.row.2
  have hs₀_lt : s₀ < m := hs0_def ▸ β₀.col.2
  have hr₁_lt : r₁ < n := hr1_def ▸ β₁.row.2
  have hs₁_lt : s₁ < m := hs1_def ▸ β₁.col.2
  have hp₀ : p₀ + 1 < n + m := by omega
  have hp₁ : p₁ + 1 < n + m := by omega
  have hr₁_mod : r₁ = (r₀ + n - d) % n := by rw [hr1_def, hr0_def, hβ₁_row]
  have hs₁_mod : s₁ = (s₀ + m - c) % m := by rw [hs1_def, hs0_def, hβ₁_col]
  have hβ1_isPos : β₁.isPos = β₀.isPos := by
    simp only [β₁, β₀, rotRoot_isPos]
  have hlam0_outer : β₀.isPos = true → lam.IsOuterCorner β₀.row β₀.col := by
    intro hb
    have h0 : lam ∈ cornerDomain β₀ := hlam
    rcases β₀ with ⟨b, row₀, col₀⟩
    dsimp only at hb
    subst hb
    exact h0
  have hlam0_inner : β₀.isPos = false → lam.IsInnerCorner β₀.row β₀.col := by
    intro hb
    have h0 : lam ∈ cornerDomain β₀ := hlam
    rcases β₀ with ⟨b, row₀, col₀⟩
    dsimp only at hb
    subst hb
    exact h0
  have hlam1_outer : β₁.isPos = true → lam'.IsOuterCorner β₁.row β₁.col := by
    intro hb
    have h1 : lam' ∈ cornerDomain β₁ := hlam'
    rcases β₁ with ⟨b, row₁, col₁⟩
    dsimp only at hb
    subst hb
    exact h1
  have hlam1_inner : β₁.isPos = false → lam'.IsInnerCorner β₁.row β₁.col := by
    intro hb
    have h1 : lam' ∈ cornerDomain β₁ := hlam'
    rcases β₁ with ⟨b, row₁, col₁⟩
    dsimp only at hb
    subst hb
    exact h1
  have hd_set_eq : (Finset.range t).filter
      (fun u ↦ w.1 ⟨u % (n + m), Nat.mod_lt u (by omega)⟩ = false) =
      (Finset.univ.filter (fun q : Fin n ↦ (partDownPos lam q).1 < t)).image
        (fun q : Fin n ↦ (partDownPos lam q).1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hw⟩
      have hu_lt : u < n + m := by omega
      simp only [w, partToWord_def, decide_eq_false_iff_not, Classical.not_not,
        Nat.mod_eq_of_lt hu_lt] at hw
      rcases Finset.mem_image.mp hw with ⟨q, _, hq⟩
      have hq_val := congrArg Fin.val hq
      exact ⟨q, by simpa [hq_val] using hu, hq_val⟩
    · rintro ⟨q, hq_lt, rfl⟩
      refine ⟨hq_lt, ?_⟩
      simp only [w, partToWord_def, decide_eq_false_iff_not, Classical.not_not,
        Nat.mod_eq_of_lt (partDownPos lam q).2]
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  have hd_card : d = (Finset.univ.filter (fun q : Fin n ↦ (partDownPos lam q).1 < t)).card := by
    dsimp only [d]
    rw [hd_set_eq, Finset.card_image_of_injective]
    intro q₁ q₂ h
    exact (partDownPos_strictMono lam).injective (Fin.ext h)
  have hpos_β0 : (partDownPos lam β₀.row).1 = r₀ + lam.parts β₀.row.rev := by
    simp only [partDownPos_def]; rw [hr0_def]
  have hne_p1 : t ≠ p₀ + 1 := by
    intro h_eq_p1
    cases hb0 : β₀.isPos
    · have hpart0 : lam.parts β₀.row.rev = s₀ + 1 := by
        rw [hs0_def]; exact (hlam0_inner hb0).1
      have hd_eq : d = r₀ := by
        rw [hd_card]
        have hfilt : Finset.univ.filter (fun q : Fin n ↦ (partDownPos lam q).1 < t) =
            Finset.univ.filter (fun q : Fin n ↦ q.1 < r₀) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hq
            by_contra hge
            have hmono : partDownPos lam β₀.row ≤ partDownPos lam q :=
              (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
            simp only [Fin.le_def, hpos_β0] at hmono
            omega
          · intro hq
            have hmono : partDownPos lam q ≤ partDownPos lam β₀.row :=
              (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
            have hne_q : q ≠ β₀.row := by intro heq; subst heq; omega
            have hlt_q : (partDownPos lam q).1 < (partDownPos lam β₀.row).1 :=
              lt_of_le_of_ne hmono
                (fun h ↦ hne_q ((partDownPos_strictMono lam).injective (Fin.ext h)))
            rw [hpos_β0] at hlt_q
            omega
        rw [hfilt]
        calc
          (Finset.univ.filter (fun q : Fin n ↦ q.1 < r₀)).card
            = (Finset.range r₀).card := by
                refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
                · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  exact Finset.mem_range.mpr hq
                · intro _ _ _ _ h; exact Fin.ext h
                · intro a ha
                  rw [Finset.mem_range] at ha
                  exact ⟨⟨a, lt_trans ha hr₀_lt⟩,
                    by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ha, rfl⟩
          _ = r₀ := Finset.card_range _
      have hc_eq : c = s₀ + 1 := by
        have hcd : c + d = t := hcd_sum
        omega
      have hs1_eq : s₁ = m - 1 := by
        rw [hs₁_mod]
        have heq2 : s₀ + m - c = m - 1 := by omega
        rw [heq2, Nat.mod_eq_of_lt (by omega)]
      have hlam'_last_pos : (partToWord lam').1 ⟨n + m - 1, by omega⟩ = true := by
        rw [hw_eq, stepWord_iterate]
        have hmod : (n + m - 1 + t) % (n + m) = p₀ := by
          have heq : n + m - 1 + t = p₀ + (n + m) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hidx : (⟨(n + m - 1 + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
            ⟨p₀, by omega⟩ := Fin.ext hmod
        rw [hidx]
        simp only [partToWord_def, decide_eq_true_eq]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
        have hq_val : q.1 + lam.parts q.rev = p₀ := congrArg Fin.val hq
        by_cases hlt : q.1 < r₀
        · have hrev_ge : (RectPartition.conjPart lam).parts β₀.col ≤ q.rev.1 := by
            rw [(hlam0_inner hb0).2, Fin.val_rev, ← hr0_def]; omega
          have hnot_lt : ¬ (s₀ < lam.parts q.rev) := by
            intro hgt
            have hlt_c := (RectPartition.lt_parts_iff_lt_conjPart lam q.rev β₀.col).mp
              (hs0_def ▸ hgt)
            omega
          omega
        · have hrev_le : q.rev ≤ β₀.row.rev := by
            simp only [Fin.le_def, Fin.val_rev, ← hr0_def]; omega
          have hanti := lam.antitone hrev_le
          omega
      have hlam'_top_lt : lam'.parts ⟨0, hn⟩ < m := by
        by_contra hge
        have hfull : lam'.parts ⟨0, hn⟩ = m := by have := lam'.le_cols ⟨0, hn⟩; omega
        simp only [partToWord_def, decide_eq_true_eq] at hlam'_last_pos
        apply hlam'_last_pos
        refine Finset.mem_image.mpr ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, Finset.mem_univ _, ?_⟩
        ext
        have hrev_n1 : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
          ext; simp [Fin.val_rev]; omega
        simp only [partDownPos_def, hrev_n1, hfull]
        omega
      have h1 := (hlam1_inner (by rw [hβ1_isPos, hb0])).1
      rw [← hs1_def, hs1_eq] at h1
      have hanti := lam'.antitone (Fin.zero_le β₁.row.rev)
      change lam'.parts β₁.row.rev ≤ lam'.parts ⟨0, hn⟩ at hanti
      omega
    · have hpart0 : lam.parts β₀.row.rev = s₀ := by
        rw [hs0_def]; exact (hlam0_outer hb0).1
      have hd_eq : d = r₀ + 1 := by
        rw [hd_card]
        have hfilt : Finset.univ.filter (fun q : Fin n ↦ (partDownPos lam q).1 < t) =
            Finset.univ.filter (fun q : Fin n ↦ q.1 ≤ r₀) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hq
            by_contra hgt
            have hmono : partDownPos lam β₀.row ≤ partDownPos lam q :=
              (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
            have hne_q : β₀.row ≠ q := by intro heq; subst heq; omega
            have hlt_q : (partDownPos lam β₀.row).1 < (partDownPos lam q).1 :=
              lt_of_le_of_ne hmono
                (fun h ↦ hne_q ((partDownPos_strictMono lam).injective (Fin.ext h)))
            rw [hpos_β0] at hlt_q
            omega
          · intro hq
            have hmono : partDownPos lam q ≤ partDownPos lam β₀.row :=
              (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
            simp only [Fin.le_def, hpos_β0] at hmono
            omega
        rw [hfilt]
        calc
          (Finset.univ.filter (fun q : Fin n ↦ q.1 ≤ r₀)).card
            = (Finset.range (r₀ + 1)).card := by
                refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
                · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  exact Finset.mem_range.mpr (by omega)
                · intro _ _ _ _ h; exact Fin.ext h
                · intro a ha
                  rw [Finset.mem_range] at ha
                  exact ⟨⟨a, by omega⟩,
                    by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
          _ = r₀ + 1 := Finset.card_range _
      have hc_eq : c = s₀ := by
        have hcd : c + d = t := hcd_sum
        omega
      have hs1_eq : s₁ = 0 := by
        rw [hs₁_mod, hc_eq]
        have heq : s₀ + m - s₀ = m := by omega
        rw [heq, Nat.mod_self]
      have hlam'_bot_zero : lam'.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
        have h1 := (hlam1_outer (by rw [hβ1_isPos, hb0])).1
        have hanti := lam'.antitone
          (by simp only [Fin.le_def, Fin.val_rev]; omega :
            β₁.row.rev ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        rw [← hs1_def, hs1_eq] at h1
        omega
      have hlam'_w0_false : (partToWord lam').1 ⟨0, by omega⟩ = false := by
        simp only [partToWord_def, decide_eq_false_iff_not, Classical.not_not]
        refine Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, Fin.ext ?_⟩
        have hrev0 : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
          ext; simp [Fin.val_rev]
        simp only [partDownPos_def, hrev0, hlam'_bot_zero]
      have hlam_wp1_true : (partToWord lam).1 ⟨p₀ + 1, hp₀⟩ = true := by
        simp only [partToWord_def, decide_eq_true_eq]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
        have hq_val : q.1 + lam.parts q.rev = p₀ + 1 := congrArg Fin.val hq
        by_cases hlt : q.1 < r₀
        · have hrev_gt : β₀.row.rev ≤ q.rev := by
            simp only [Fin.le_def, Fin.val_rev]; omega
          have hanti := lam.antitone hrev_gt
          omega
        · have hne : q.1 ≠ r₀ := by
            intro heq
            have hqrev : q.rev = β₀.row.rev := by ext; simp [Fin.val_rev, heq, ← hr0_def]
            rw [hqrev, hpart0] at hq_val
            omega
          have hrev_lt : q.rev.1 < (RectPartition.conjPart lam).parts β₀.col := by
            rw [(hlam0_outer hb0).2, Fin.val_rev]
            omega
          have hpart_gt : s₀ < lam.parts q.rev := by
            rw [hs0_def]
            exact (RectPartition.lt_parts_iff_lt_conjPart lam q.rev β₀.col).mpr hrev_lt
          omega
      rw [hw_eq, stepWord_iterate] at hlam'_w0_false
      have hmod0 : (0 + t) % (n + m) = p₀ + 1 := by
        rw [zero_add, h_eq_p1, Nat.mod_eq_of_lt hp₀]
      have hidx0 : (⟨(0 + t) % (n + m), Nat.mod_lt _ (by omega)⟩ : Fin (n + m)) =
          ⟨p₀ + 1, hp₀⟩ := Fin.ext hmod0
      rw [hidx0, hlam_wp1_true] at hlam'_w0_false
      cases hlam'_w0_false
  let p₀' : ℕ := (p₀ + (n + m) - t) % (n + m)
  have hp1_eq_p0' : p₁ = p₀' := by
    by_cases h_eq_p0 : β₀.isPos = true ∧ t = p₀
    · obtain ⟨hb0, h_eq_p0⟩ := h_eq_p0
      have hpart0 : lam.parts β₀.row.rev = s₀ := by
        rw [hs0_def]; exact (hlam0_outer hb0).1
      have hd_eq : d = r₀ := by
        rw [hd_card]
        have hfilt : Finset.univ.filter (fun q : Fin n ↦ (partDownPos lam q).1 < t) =
            Finset.univ.filter (fun q : Fin n ↦ q.1 < r₀) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hq
            by_contra hge
            have hmono : partDownPos lam β₀.row ≤ partDownPos lam q :=
              (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
            simp only [Fin.le_def, hpos_β0] at hmono
            omega
          · intro hq
            have hmono : partDownPos lam q ≤ partDownPos lam β₀.row :=
              (partDownPos_strictMono lam).monotone (by simp only [Fin.le_def]; omega)
            have hne_q : q ≠ β₀.row := by intro heq; subst heq; omega
            have hlt_q : (partDownPos lam q).1 < (partDownPos lam β₀.row).1 :=
              lt_of_le_of_ne hmono
                (fun h ↦ hne_q ((partDownPos_strictMono lam).injective (Fin.ext h)))
            rw [hpos_β0] at hlt_q
            omega
        rw [hfilt]
        calc
          (Finset.univ.filter (fun q : Fin n ↦ q.1 < r₀)).card
            = (Finset.range r₀).card := by
                refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
                · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                  exact Finset.mem_range.mpr hq
                · intro _ _ _ _ h; exact Fin.ext h
                · intro a ha
                  rw [Finset.mem_range] at ha
                  exact ⟨⟨a, lt_trans ha hr₀_lt⟩,
                    by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ha, rfl⟩
          _ = r₀ := Finset.card_range _
      have hc_eq : c = s₀ := by
        have hcd : c + d = t := hcd_sum
        omega
      have hs1_eq : s₁ = 0 := by
        rw [hs₁_mod, hc_eq]
        have heq : s₀ + m - s₀ = m := by omega
        rw [heq, Nat.mod_self]
      have hr1_eq : r₁ = 0 := by
        rw [hr₁_mod, hd_eq]
        have heq : r₀ + n - r₀ = n := by omega
        rw [heq, Nat.mod_self]
      rw [hp1_def, hr1_eq, hs1_eq, add_zero]
      dsimp only [p₀']
      have heq : p₀ + (n + m) - t = n + m := by omega
      rw [heq, Nat.mod_self]
    · refine outerCorner_cycle_pos_eq hn hm ht hw_eq rfl rfl hcd_sum hc_le_m hd_le_n hr0_def hs0_def
        hr1_def hs1_def hp0_def hp1_def hp₀ hp₁ hr₁_mod hs₁_mod
        hβ1_isPos hlam0_outer hlam0_inner hlam1_outer hlam1_inner hd_card hpos_β0 hne_p1 ?_
      intro hb0 htp0
      exact h_eq_p0 ⟨hb0, htp0⟩
  have hswap0 : ∀ (h0 : β₀.row.1 + β₀.col.1 + 1 < n + m),
      swapWord (β₀.row.1 + β₀.col.1) h0 (partToWord lam) = swapWord p₀ hp₀ (partToWord lam) := by
    intro h0
    have hp0' : β₀.row.1 + β₀.col.1 = p₀ := by rw [← hr0_def, ← hs0_def, hp0_def]
    subst hp0'; rfl
  have hswap1 : ∀ (h1 : β₁.row.1 + β₁.col.1 + 1 < n + m),
      swapWord (β₁.row.1 + β₁.col.1) h1 (partToWord lam') =
        swapWord p₁ hp₁ (partToWord lam') := by
    intro h1
    have hp1' : β₁.row.1 + β₁.col.1 = p₁ := by rw [← hr1_def, ← hs1_def, hp1_def]
    subst hp1'; rfl
  have hword_step : partToWord (cornerStep β₁ lam') =
      (stepWord (by omega))^[t] (partToWord (cornerStep β₀ lam)) := by
    rw [partToWord_cornerStep hlam', partToWord_cornerStep hlam, hswap0, hswap1, hw_eq]
    by_cases htp : t ≤ p₀
    · rw [stepWord_swapWord_of_le (by omega) hp₀ htp]
      have hp0'_eq : p₀' = p₀ - t := by
        dsimp only [p₀']
        have heq : p₀ + (n + m) - t = (p₀ - t) + (n + m) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hp1_sub : p₁ = p₀ - t := hp1_eq_p0'.trans hp0'_eq
      subst hp1_sub
      rfl
    · have hge_p2 : p₀ + 2 ≤ t := by omega
      rw [stepWord_swapWord_of_ge (by omega) hp₀ hge_p2 ht]
      have hp0'_eq : p₀' = p₀ + (n + m) - t := by
        dsimp only [p₀']; exact Nat.mod_eq_of_lt (by omega)
      have hp1_add : p₁ = p₀ + (n + m) - t := hp1_eq_p0'.trans hp0'_eq
      subst hp1_add
      rfl
  have hrot_swap : rotNum hn hm (partToWord (cornerStep β₀ lam)) (i * n + j * m) t =
      i' * n + j' * m := by
    rw [hk_eq, partToWord_cornerStep hlam, hswap0]
    exact rotNum_swapWord_eq hn hm hp₀ ht hne_p1 (partToWord lam) (i * n + j * m)
  refine (partIntRel_iff hn hm _ _ _ _).mpr ⟨t, ht, ?_⟩
  rw [stepWordNum_iterate, hword_step, hrot_swap]

end GroupoidActionF

end Papers.arxiv_2412_16259
