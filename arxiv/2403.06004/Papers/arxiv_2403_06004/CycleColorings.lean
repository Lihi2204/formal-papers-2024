module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.CycleSmallCases

/-!
# Section 2.1 Main Theorem on Cycle Graphs (`thm1` and Case 6)

Formalizes Case 6 (`n = 14` or `16 ≤ n`, `advance.tex:191-225`) and the full cycle theorem
`thm1` (`advance.tex:110-124`, `\label{thm1}`) of Bustan, Salman, and Putri (`arXiv:2403.06004v1`),
including the erratum witness `thm1_case6_odd_coloring_erratum` at `n = 19`, the repaired odd
coloring `case6OddColoring`, and the even coloring `case6EvenColoring`.
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

private lemma isRainbowVertex_of_list_nodup'' {V α : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} {c : V → α} (h : (p.internalVertices.map c).Nodup) :
    p.IsRainbowVertex c :=
  (Walk.isRainbowVertex_iff).mpr h

private lemma fin_sub_val_add_sub_val {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    (v - u).val + (u - v).val = n := by
  have : NeZero n := u.neZero
  have hpos : 0 < (v - u).val := Nat.pos_of_ne_zero fun h ↦ hne (sub_eq_zero.mp (Fin.ext h)).symm
  have h0 : ((v - u) + (u - v)).val = 0 := by
    rw [show (v - u) + (u - v) = 0 by rw [sub_add_sub_cancel, sub_self], Fin.val_zero]
  rw [Fin.val_add] at h0
  rcases lt_or_ge ((v - u).val + (u - v).val) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h0
    omega
  · have hsub : (v - u).val + (u - v).val - n < n := by
      have := (v - u).isLt
      have := (u - v).isLt
      omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at h0
    omega

private lemma isRainbowVertexColoring_cycleGraph_of_color_dist_ge {n k D : ℕ} [NeZero n]
    (hn : 3 ≤ n) (c : Fin n → Fin k) (hD : n / 2 ≤ D + 1)
    (hdist : ∀ x y : Fin n, x ≠ y → c x = c y → D ≤ min (y - x).val (x - y).val) :
    (cycleGraph n).IsRainbowVertexColoring c := by
  rw [isRainbowVertexColoring_iff]
  intro u v huv
  have hshort : ∀ (a b : Fin n), a ≠ b → (b - a).val ≤ n / 2 →
      ∃ p : (cycleGraph n).Walk a b, p.IsPath ∧ p.IsRainbowVertex c := by
    intro a b hab hd
    have hEnd : a + Fin.ofNat n (b - a).val = b := by
      have h1 : Fin.ofNat n (b - a).val = b - a := by ext; simp
      rw [h1, add_sub_cancel]
    refine ⟨(walkCycleForward n hn a (b - a).val).copy rfl hEnd, ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact isPath_walkCycleForward n hn a (b - a).isLt
    · rw [Walk.isRainbowVertex_copy]
      refine isRainbowVertex_of_list_nodup'' ?_
      rw [internalVertices_walkCycleForward, List.map_map]
      refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
      rw [List.mem_range] at ht₁ ht₂
      by_contra hne
      have hpair : ∀ s₁ s₂ : ℕ, s₁ < s₂ → s₂ < (b - a).val - 1 →
          c (a + Fin.ofNat n (s₁ + 1)) = c (a + Fin.ofNat n (s₂ + 1)) → False := by
        intro s₁ s₂ hs₁₂ hs₂ hc_eq
        let x := a + Fin.ofNat n (s₁ + 1)
        let y := a + Fin.ofNat n (s₂ + 1)
        have hba_lt : (b - a).val < n := (b - a).isLt
        have hx : (Fin.ofNat n (s₁ + 1)).val = s₁ + 1 := by
          simp [Nat.mod_eq_of_lt (by omega : s₁ + 1 < n)]
        have hy : (Fin.ofNat n (s₂ + 1)).val = s₂ + 1 := by
          simp [Nat.mod_eq_of_lt (by omega : s₂ + 1 < n)]
        have hle : Fin.ofNat n (s₁ + 1) ≤ Fin.ofNat n (s₂ + 1) := Fin.le_def.mpr (by omega)
        have hyx : (y - x).val = s₂ - s₁ := by
          have hsub : y - x = Fin.ofNat n (s₂ + 1) - Fin.ofNat n (s₁ + 1) := by
            dsimp [x, y]
            exact add_sub_add_left_eq_sub _ _ a
          rw [hsub, Fin.sub_val_of_le hle, hx, hy]
          omega
        have hxy : x ≠ y := fun h ↦ by
          have h0 : (y - x).val = 0 := by simp [h]
          omega
        have hmin := (hdist x y hxy hc_eq).trans (min_le_left _ _)
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair t₁ t₂ hlt ht₂ heq
      · exact hpair t₂ t₁ hgt ht₁ heq.symm
  have hsum := fin_sub_val_add_sub_val huv
  rcases le_or_gt (v - u).val (n / 2) with hle | hgt
  · exact hshort u v huv hle
  · obtain ⟨p, hp, hrb⟩ := hshort v u huv.symm (by omega)
    exact ⟨p.reverse, hp.reverse, hrb.reverse⟩

/-- Unadjusted odd coloring from `advance.tex:198-204` (`n = 19`, `m = ⌈n/2⌉ = 10`, shifted to
`Fin 10`), assigning `v₁₀` (`9`) color `9` and `vᵢ` (`i ≠ 9`) color `((i + 1) mod 10) - 1`. -/
def case6OddUnadjusted19 (i : Fin 19) : Fin 10 :=
  if i.val + 1 = 10 then 9 else ⟨(i.val + 1) % 10 - 1, by omega⟩

/-- Definitional expansion of `case6OddUnadjusted19`. -/
theorem case6OddUnadjusted19_def :
    case6OddUnadjusted19 = fun i : Fin 19 ↦
      if i.val + 1 = 10 then 9 else ⟨(i.val + 1) % 10 - 1, by omega⟩ := by
  unfold case6OddUnadjusted19
  rfl

/-- Pointwise evaluation of `case6OddUnadjusted19`. -/
@[simp]
theorem case6OddUnadjusted19_apply (i : Fin 19) :
    case6OddUnadjusted19 i = if i.val + 1 = 10 then 9 else ⟨(i.val + 1) % 10 - 1, by omega⟩ := by
  rw [case6OddUnadjusted19_def]

/-- **Case 6 odd-coloring erratum witness** (`advance.tex:198-206`): for `n = 19` (`m = 10` even),
the unadjusted coloring `case6OddUnadjusted19` gives vertices `4` (`v₅`) and `14` (`v₁₅`)
identical color codes and hence is not a locating rainbow coloring. -/
theorem thm1_case6_odd_coloring_erratum :
    (cycleGraph 19).colorCode case6OddUnadjusted19 4 =
      (cycleGraph 19).colorCode case6OddUnadjusted19 14 ∧
    ¬ (cycleGraph 19).IsLocatingRainbowColoring case6OddUnadjusted19 := by
  have hcode : (cycleGraph 19).colorCode case6OddUnadjusted19 4 =
      (cycleGraph 19).colorCode case6OddUnadjusted19 14 := by
    funext a
    rw [colorCode_apply, colorCode_apply,
      colorClassEDist_cycleGraph_eq_finCycleColorDist (by omega),
      colorClassEDist_cycleGraph_eq_finCycleColorDist (by omega)]
    have ha : finCycleColorDist 19 10 case6OddUnadjusted19 4 a =
        finCycleColorDist 19 10 case6OddUnadjusted19 14 a := by
      revert a
      decide
    rw [ha]
  refine ⟨hcode, fun hc ↦ absurd (hc.injective_colorCode hcode) (by decide)⟩

/-- Base cyclic coloring on `C_{2m - 1}` (`9 ≤ m`) matching `advance.tex:198-204` in `0`-indexed
coordinates: vertex `m - 1` receives color `m - 1`, `i < m - 1` receives `i`, and `m ≤ i`
receives `i - m`. -/
def case6OddBase (m : ℕ) (hm : 9 ≤ m) (i : Fin (2 * m - 1)) : Fin m :=
  if i.val = m - 1 then ⟨m - 1, by omega⟩
  else if h : i.val < m - 1 then ⟨i.val, by omega⟩
  else ⟨i.val - m, by have := i.isLt; omega⟩

/-- Definitional expansion of `case6OddBase`. -/
theorem case6OddBase_def (m : ℕ) (hm : 9 ≤ m) :
    case6OddBase m hm = fun i : Fin (2 * m - 1) ↦
      if i.val = m - 1 then ⟨m - 1, by omega⟩
      else if h : i.val < m - 1 then ⟨i.val, by omega⟩
      else ⟨i.val - m, by have := i.isLt; omega⟩ := by
  unfold case6OddBase
  rfl

/-- Pointwise evaluation of `case6OddBase`. -/
@[simp]
theorem case6OddBase_apply (m : ℕ) (hm : 9 ≤ m) (i : Fin (2 * m - 1)) :
    case6OddBase m hm i =
      if i.val = m - 1 then ⟨m - 1, by omega⟩
      else if h : i.val < m - 1 then ⟨i.val, by omega⟩
      else ⟨i.val - m, by have := i.isLt; omega⟩ := by
  rw [case6OddBase_def]

/-- Repaired locating rainbow `m`-coloring of `C_{2m - 1}` (`9 ≤ m`): agrees with `case6OddBase`
for odd `m`, and swaps the colors of vertices `3 * m / 2 - 1` and `3 * m / 2` when `m` is even. -/
def case6OddColoring (m : ℕ) (hm : 9 ≤ m) (i : Fin (2 * m - 1)) : Fin m :=
  if Even m then
    if i.val = 3 * m / 2 - 1 then case6OddBase m hm ⟨3 * m / 2, by omega⟩
    else if i.val = 3 * m / 2 then case6OddBase m hm ⟨3 * m / 2 - 1, by omega⟩
    else case6OddBase m hm i
  else case6OddBase m hm i

/-- Definitional expansion of `case6OddColoring`. -/
theorem case6OddColoring_def (m : ℕ) (hm : 9 ≤ m) :
    case6OddColoring m hm = fun i : Fin (2 * m - 1) ↦
      if Even m then
        if i.val = 3 * m / 2 - 1 then case6OddBase m hm ⟨3 * m / 2, by omega⟩
        else if i.val = 3 * m / 2 then case6OddBase m hm ⟨3 * m / 2 - 1, by omega⟩
        else case6OddBase m hm i
      else case6OddBase m hm i := by
  unfold case6OddColoring
  rfl

/-- Pointwise evaluation of `case6OddColoring`. -/
@[simp]
theorem case6OddColoring_apply (m : ℕ) (hm : 9 ≤ m) (i : Fin (2 * m - 1)) :
    case6OddColoring m hm i =
      if Even m then
        if i.val = 3 * m / 2 - 1 then case6OddBase m hm ⟨3 * m / 2, by omega⟩
        else if i.val = 3 * m / 2 then case6OddBase m hm ⟨3 * m / 2 - 1, by omega⟩
        else case6OddBase m hm i
      else case6OddBase m hm i := by
  rw [case6OddColoring_def]

private lemma case6OddBase_val (m : ℕ) (hm : 9 ≤ m) (i : Fin (2 * m - 1)) :
    (case6OddBase m hm i).val =
      if i.val = m - 1 then m - 1 else if i.val < m - 1 then i.val else i.val - m := by
  rw [case6OddBase_apply]
  split_ifs <;> rfl

private lemma case6OddColoring_val (m : ℕ) (hm : 9 ≤ m) (i : Fin (2 * m - 1)) :
    (case6OddColoring m hm i).val =
      if Even m ∧ i.val = 3 * m / 2 - 1 then 3 * m / 2 - m
      else if Even m ∧ i.val = 3 * m / 2 then 3 * m / 2 - 1 - m
      else if i.val = m - 1 then m - 1
      else if i.val < m - 1 then i.val
      else i.val - m := by
  rw [case6OddColoring_apply]
  by_cases hev : Even m
  · by_cases h1 : i.val = 3 * m / 2 - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), case6OddBase_val]
      simp only [hev, h1, true_and, ↓reduceIte]
      split_ifs <;> omega
    · by_cases h2 : i.val = 3 * m / 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), case6OddBase_val]
        simp only [hev, h2, true_and, ↓reduceIte]
        split_ifs <;> omega
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), case6OddBase_val]
        simp [hev, h1, h2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), case6OddBase_val]
    simp [hev]

private lemma case6OddColoring_val_eq_sub_one_iff (m : ℕ) (hm : 9 ≤ m)
    (i : Fin (2 * m - 1)) :
    case6OddColoring m hm i = ⟨m - 1, by omega⟩ ↔ i.val = m - 1 := by
  have hi := i.isLt
  rw [Fin.ext_iff, case6OddColoring_val]
  dsimp only
  split_ifs <;> omega

private lemma case6OddColoring_val_of_ne (m : ℕ) (hm : 9 ≤ m) (i : Fin (2 * m - 1))
    (hne : i.val ≠ m - 1) :
    (case6OddColoring m hm i).val =
      if i.val < m - 1 then i.val
      else if Even m ∧ i.val = 3 * m / 2 - 1 then 3 * m / 2 - m
      else if Even m ∧ i.val = 3 * m / 2 then 3 * m / 2 - 1 - m
      else i.val - m := by
  have hi := i.isLt
  rw [case6OddColoring_val]
  split_ifs <;> omega

private lemma case6OddColoring_pair_structure (m : ℕ) (hm : 9 ≤ m)
    {x y : Fin (2 * m - 1)} (hxy : x.val < y.val)
    (hc : case6OddColoring m hm x = case6OddColoring m hm y) :
    (x.val < m - 1 ∧ m ≤ y.val) ∧
      m - 2 ≤ min (y - x).val (x - y).val ∧
      x.val + y.val ≠ 2 * m - 2 := by
  have hxlt := x.isLt
  have hylt := y.isLt
  have hx_ne : x.val ≠ m - 1 := by
    intro hxm
    have hy1 := (case6OddColoring_val_eq_sub_one_iff m hm x).mpr hxm
    have hym := (case6OddColoring_val_eq_sub_one_iff m hm y).mp (hc.symm.trans hy1)
    omega
  have hy_ne : y.val ≠ m - 1 := by
    intro hym
    have hx1 := (case6OddColoring_val_eq_sub_one_iff m hm y).mpr hym
    have hxm := (case6OddColoring_val_eq_sub_one_iff m hm x).mp (hc.trans hx1)
    omega
  have hv := congrArg Fin.val hc
  rw [case6OddColoring_val_of_ne m hm x hx_ne,
    case6OddColoring_val_of_ne m hm y hy_ne] at hv
  have hyx_val : (y - x).val = y.val - x.val := by
    rw [Fin.sub_val_of_le (Fin.le_def.mpr hxy.le)]
  have hxy_val : (x - y).val = (2 * m - 1) - (y.val - x.val) := by
    have hsum := fin_sub_val_add_sub_val (Fin.ne_of_lt hxy)
    omega
  rw [hyx_val, hxy_val]
  by_cases hev : Even m
  · have hm2 : m % 2 = 0 := Nat.even_iff.mp hev
    simp only [hev, true_and] at hv
    split_ifs at hv <;> omega
  · simp only [hev, false_and, ↓reduceIte] at hv
    split_ifs at hv
    · omega
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      intro hsum
      exact hev (Nat.even_iff.mpr (by omega))
    · omega
    · omega

/-- For every `m ≥ 9`, `case6OddColoring m hm` is a locating rainbow `m`-coloring of
`cycleGraph (2 * m - 1)`. -/
theorem case6OddColoring_isLocatingRainbowColoring (m : ℕ) (hm : 9 ≤ m) :
    (cycleGraph (2 * m - 1)).IsLocatingRainbowColoring (case6OddColoring m hm) := by
  have : NeZero (2 * m - 1) := ⟨by omega⟩
  refine isLocatingRainbowColoring_iff.mpr ⟨?_, ?_⟩
  · refine isRainbowVertexColoring_cycleGraph_of_color_dist_ge (D := m - 2) (by omega)
      (case6OddColoring m hm) (by omega) fun x y hxy hc ↦ ?_
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact (case6OddColoring_pair_structure m hm hlt hc).2.1
    · rw [Nat.min_comm]
      exact (case6OddColoring_pair_structure m hm hgt hc.symm).2.1
  · intro u v hcode
    by_contra huv
    have hpair : ∀ {a b : Fin (2 * m - 1)}, a.val < b.val →
        (cycleGraph (2 * m - 1)).colorCode (case6OddColoring m hm) a =
          (cycleGraph (2 * m - 1)).colorCode (case6OddColoring m hm) b → False := by
      intro a b hab hcd
      have hca : case6OddColoring m hm a = case6OddColoring m hm b := by
        have h0 : (cycleGraph (2 * m - 1)).colorClassEDist (case6OddColoring m hm) b
            (case6OddColoring m hm a) = 0 := by
          have h := congrFun hcd (case6OddColoring m hm a)
          simpa only [colorCode_apply, colorClassEDist_self] using h.symm
        exact (colorClassEDist_eq_zero_iff.mp h0).symm
      obtain ⟨⟨ha_lt, hb_ge⟩, _, hsum_ne⟩ := case6OddColoring_pair_structure m hm hab hca
      let col : Fin m := ⟨m - 1, by omega⟩
      let z₀ : Fin (2 * m - 1) := ⟨m - 1, by omega⟩
      have hz₀ : case6OddColoring m hm z₀ = col :=
        (case6OddColoring_val_eq_sub_one_iff m hm z₀).mpr rfl
      have hdist_eq : ∀ w : Fin (2 * m - 1),
          (cycleGraph (2 * m - 1)).colorClassEDist (case6OddColoring m hm) w col =
            (cycleGraph (2 * m - 1)).edist w z₀ := fun w ↦ by
        refine le_antisymm (colorClassEDist_le_edist hz₀) ?_
        rw [colorClassEDist_def]
        refine le_sInf ?_
        rintro _ ⟨w', hw', rfl⟩
        have hw'_eq : w' = z₀ :=
          Fin.ext ((case6OddColoring_val_eq_sub_one_iff m hm w').mp hw')
        rw [hw'_eq]
      have hed : (cycleGraph (2 * m - 1)).edist a z₀ =
          (cycleGraph (2 * m - 1)).edist b z₀ := by
        rw [← hdist_eq a, ← hdist_eq b]
        exact congrFun hcd col
      rw [cycleGraph_edist_eq (by omega), cycleGraph_edist_eq (by omega)] at hed
      have hnat := Nat.cast_injective (R := ℕ∞) hed
      have hza_le : a ≤ z₀ := Fin.le_def.mpr ha_lt.le
      have hza_val : (z₀ - a).val = m - 1 - a.val := Fin.sub_val_of_le hza_le
      have haz_val : (a - z₀).val = 2 * m - 1 - (m - 1 - a.val) := by
        have hsum := fin_sub_val_add_sub_val (Fin.ne_of_lt (show a < z₀ from ha_lt))
        omega
      have hzb_le : z₀ ≤ b := Fin.le_def.mpr (by omega)
      have hbz_val : (b - z₀).val = b.val - (m - 1) := Fin.sub_val_of_le hzb_le
      have hzb_val : (z₀ - b).val = 2 * m - 1 - (b.val - (m - 1)) := by
        have hsum := fin_sub_val_add_sub_val (Fin.ne_of_lt (show z₀ < b by
          change m - 1 < b.val; omega))
        omega
      have hb_lt := b.isLt
      rw [hza_val, haz_val, hbz_val, hzb_val] at hnat
      omega
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hpair hlt hcode
    · exact hpair hgt hcode.symm

/-- Locating rainbow `m`-coloring of `C_{2m}` (`7 ≤ m`, `advance.tex:208-222`) in `0`-indexed
coordinates: `2 * m - 1 ↦ m - 2`, `2 * m - 2 ↦ m - 1`, and all other `i` map to `i.val % m`. -/
def case6EvenColoring (m : ℕ) (hm : 7 ≤ m) (i : Fin (2 * m)) : Fin m :=
  if i.val = 2 * m - 1 then ⟨m - 2, by omega⟩
  else if i.val = 2 * m - 2 then ⟨m - 1, by omega⟩
  else ⟨i.val % m, Nat.mod_lt _ (by omega)⟩

/-- Definitional expansion of `case6EvenColoring`. -/
theorem case6EvenColoring_def (m : ℕ) (hm : 7 ≤ m) :
    case6EvenColoring m hm = fun i : Fin (2 * m) ↦
      if i.val = 2 * m - 1 then ⟨m - 2, by omega⟩
      else if i.val = 2 * m - 2 then ⟨m - 1, by omega⟩
      else ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ := by
  unfold case6EvenColoring
  rfl

/-- Pointwise evaluation of `case6EvenColoring`. -/
@[simp]
theorem case6EvenColoring_apply (m : ℕ) (hm : 7 ≤ m) (i : Fin (2 * m)) :
    case6EvenColoring m hm i =
      if i.val = 2 * m - 1 then ⟨m - 2, by omega⟩
      else if i.val = 2 * m - 2 then ⟨m - 1, by omega⟩
      else ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ := by
  rw [case6EvenColoring_def]

private lemma case6EvenColoring_val (m : ℕ) (hm : 7 ≤ m) (i : Fin (2 * m)) :
    (case6EvenColoring m hm i).val =
      if i.val < m then i.val
      else if i.val < 2 * m - 2 then i.val - m
      else if i.val = 2 * m - 2 then m - 1
      else m - 2 := by
  have hi := i.isLt
  rw [case6EvenColoring_apply]
  by_cases h1 : i.val = 2 * m - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    dsimp only
    split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : i.val = 2 * m - 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      dsimp only
      split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      dsimp only
      by_cases h3 : i.val < m
      · rw [Nat.mod_eq_of_lt h3]
        split_ifs
        omega
      · have hadd : i.val = (i.val - m) + m := by omega
        have hmod : i.val % m = i.val - m := by
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        split_ifs <;> omega

private lemma case6EvenColoring_pair_structure (m : ℕ) (hm : 7 ≤ m)
    {x y : Fin (2 * m)} (hxy : x.val < y.val)
    (hc : case6EvenColoring m hm x = case6EvenColoring m hm y) :
    (x.val = m - 2 ∧ y.val = 2 * m - 1) ∨
      (x.val = m - 1 ∧ y.val = 2 * m - 2) ∨
      (x.val < m - 2 ∧ y.val = x.val + m) := by
  have hx := x.isLt
  have hy := y.isLt
  have hv := congrArg Fin.val hc
  rw [case6EvenColoring_val m hm x, case6EvenColoring_val m hm y] at hv
  split_ifs at hv <;> omega

/-- For every `m ≥ 7`, `case6EvenColoring m hm` is a locating rainbow `m`-coloring of
`cycleGraph (2 * m)`. -/
theorem case6EvenColoring_isLocatingRainbowColoring (m : ℕ) (hm : 7 ≤ m) :
    (cycleGraph (2 * m)).IsLocatingRainbowColoring (case6EvenColoring m hm) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  refine isLocatingRainbowColoring_iff.mpr ⟨?_, ?_⟩
  · refine isRainbowVertexColoring_cycleGraph_of_color_dist_ge (D := m - 1) (by omega)
      (case6EvenColoring m hm) (by omega) fun x y hxy hc ↦ ?_
    have hdist_lt : ∀ {a b : Fin (2 * m)}, a.val < b.val →
        case6EvenColoring m hm a = case6EvenColoring m hm b →
        m - 1 ≤ min (b - a).val (a - b).val := fun {a b} hab hcab ↦ by
      have ha := a.isLt
      have hb := b.isLt
      have hba_val : (b - a).val = b.val - a.val := Fin.sub_val_of_le (Fin.le_def.mpr hab.le)
      have hab_val : (a - b).val = 2 * m - (b.val - a.val) := by
        have hsum := fin_sub_val_add_sub_val (Fin.ne_of_lt hab)
        omega
      rw [hba_val, hab_val]
      rcases case6EvenColoring_pair_structure m hm hab hcab with
        ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ | ⟨ha_lt, hb_eq⟩ <;> omega
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hdist_lt hlt hc
    · rw [Nat.min_comm]
      exact hdist_lt hgt hc.symm
  · intro u v hcode
    by_contra huv
    have hzero_iff : ∀ w : Fin (2 * m),
        case6EvenColoring m hm w = 0 ↔ w.val = 0 ∨ w.val = m := fun w ↦ by
      have hw := w.isLt
      rw [Fin.ext_iff, case6EvenColoring_val m hm w, Fin.val_zero]
      split_ifs <;> omega
    have hm1_iff : ∀ w : Fin (2 * m),
        case6EvenColoring m hm w = ⟨m - 1, by omega⟩ ↔
          w.val = m - 1 ∨ w.val = 2 * m - 2 := fun w ↦ by
      have hw := w.isLt
      rw [Fin.ext_iff, case6EvenColoring_val m hm w]
      dsimp only
      split_ifs <;> omega
    have hed2 : ∀ {x y : Fin (2 * m)},
        (x.val + 2 ≤ y.val ∧ y.val + 2 ≤ x.val + 2 * m) ∨
        (y.val + 2 ≤ x.val ∧ x.val + 2 ≤ y.val + 2 * m) →
        (2 : ℕ∞) ≤ (cycleGraph (2 * m)).edist x y := by
      have hle : ∀ {p q : Fin (2 * m)}, p.val + 2 ≤ q.val → q.val + 2 ≤ p.val + 2 * m →
          (2 : ℕ∞) ≤ (cycleGraph (2 * m)).edist p q := by
        intro p q h1 h2
        have hne : p ≠ q := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
        have hsub := Fin.sub_val_of_le (Fin.le_def.mpr (by omega : p.val ≤ q.val))
        have hsum := fin_sub_val_add_sub_val hne
        rw [cycleGraph_edist_eq (by omega), show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl, Nat.cast_le]
        exact le_min (by omega) (by omega)
      rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hle h1 h2
      · rw [cycleGraph_edist_eq (by omega), Nat.min_comm, ← cycleGraph_edist_eq (by omega)]
        exact hle h1 h2
    have hpair : ∀ {a b : Fin (2 * m)}, a.val < b.val →
        (cycleGraph (2 * m)).colorCode (case6EvenColoring m hm) a =
          (cycleGraph (2 * m)).colorCode (case6EvenColoring m hm) b → False := by
      intro a b hab hcd
      have hca : case6EvenColoring m hm a = case6EvenColoring m hm b := by
        have h0 : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b
            (case6EvenColoring m hm a) = 0 := by
          have h := congrFun hcd (case6EvenColoring m hm a)
          simpa only [colorCode_apply, colorClassEDist_self] using h.symm
        exact (colorClassEDist_eq_zero_iff.mp h0).symm
      rcases case6EvenColoring_pair_structure m hm hab hca with
        ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ | ⟨ha_lt, hb_eq⟩
      · have hcd0 : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) a 0 =
            (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b 0 := by
          simpa only [colorCode_apply] using congrFun hcd 0
        have hb_le : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b 0 ≤ 1 := by
          let w₀ : Fin (2 * m) := 0
          have hw₀ : case6EvenColoring m hm w₀ = 0 := (hzero_iff w₀).mpr (Or.inl rfl)
          have hle := (colorClassEDist_le_edist hw₀).trans_eq
            (cycleGraph_edist_eq (by omega) b w₀)
          have hwb : (w₀ - b).val = 1 := by
            have hsum := fin_sub_val_add_sub_val
              (Fin.ne_of_gt (Fin.lt_def.mpr (by change 0 < b.val; omega) : w₀ < b))
            have hb0 : (b - w₀).val = b.val := by simp [w₀]
            omega
          exact hle.trans (Nat.cast_le.mpr ((min_le_left _ _).trans_eq hwb))
        have ha_ge : (2 : ℕ∞) ≤
            (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) a 0 := by
          rw [colorClassEDist_def]
          refine le_sInf ?_
          rintro _ ⟨w, hw, rfl⟩
          exact hed2 (by rcases (hzero_iff w).mp hw with hw0 | hwm <;> omega)
        exact absurd (ha_ge.trans (hcd0.trans_le hb_le)) (by decide)
      · have hcd0 : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) a 0 =
            (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b 0 := by
          simpa only [colorCode_apply] using congrFun hcd 0
        have ha_le : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) a 0 ≤ 1 := by
          let wm : Fin (2 * m) := ⟨m, by omega⟩
          have hwm : case6EvenColoring m hm wm = 0 := (hzero_iff wm).mpr (Or.inr rfl)
          have hle := (colorClassEDist_le_edist hwm).trans_eq
            (cycleGraph_edist_eq (by omega) a wm)
          have hwa : (wm - a).val = 1 := by
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by change a.val ≤ m; omega))]
            change m - a.val = 1
            omega
          exact hle.trans (Nat.cast_le.mpr ((min_le_left _ _).trans_eq hwa))
        have hb_ge : (2 : ℕ∞) ≤
            (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b 0 := by
          rw [colorClassEDist_def]
          refine le_sInf ?_
          rintro _ ⟨w, hw, rfl⟩
          exact hed2 (by rcases (hzero_iff w).mp hw with hw0 | hwm <;> omega)
        exact absurd (hb_ge.trans (hcd0.symm.trans_le ha_le)) (by decide)
      · let col : Fin m := ⟨m - 1, by omega⟩
        have hcdm : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) a col =
            (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b col := by
          simpa only [colorCode_apply] using congrFun hcd col
        let w₁ : Fin (2 * m) := ⟨m - 1, by omega⟩
        let w₂ : Fin (2 * m) := ⟨2 * m - 2, by omega⟩
        let k : ℕ := a.val
        let d : ℕ := min (k + 1) (m - 2 - k)
        have hw₁ : case6EvenColoring m hm w₁ = col := (hm1_iff w₁).mpr (Or.inl rfl)
        have hw₂ : case6EvenColoring m hm w₂ = col := (hm1_iff w₂).mpr (Or.inr rfl)
        have hb_le₁ : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b col ≤
            ↑(k + 1) := by
          have hle := (colorClassEDist_le_edist hw₁).trans_eq
            (cycleGraph_edist_eq (by omega) b w₁)
          have hbw : (b - w₁).val = k + 1 := by
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by change m - 1 ≤ b.val; omega))]
            change b.val - (m - 1) = a.val + 1; omega
          exact hle.trans (Nat.cast_le.mpr ((min_le_right _ _).trans_eq hbw))
        have hb_le₂ : (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b col ≤
            ↑(m - 2 - k) := by
          have hle := (colorClassEDist_le_edist hw₂).trans_eq
            (cycleGraph_edist_eq (by omega) b w₂)
          have hwb : (w₂ - b).val = m - 2 - k := by
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by change b.val ≤ 2 * m - 2; omega))]
            change 2 * m - 2 - b.val = m - 2 - a.val; omega
          exact hle.trans (Nat.cast_le.mpr ((min_le_left _ _).trans_eq hwb))
        have hb_le :
            (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) b col ≤ ↑d := by
          rcases le_total (k + 1) (m - 2 - k) with hle | hge
          · simpa only [d, min_eq_left hle] using hb_le₁
          · simpa only [d, min_eq_right hge] using hb_le₂
        have ha_ge : (↑(d + 1) : ℕ∞) ≤
            (cycleGraph (2 * m)).colorClassEDist (case6EvenColoring m hm) a col := by
          rw [colorClassEDist_def]
          refine le_sInf ?_
          rintro _ ⟨w, hw, rfl⟩
          rw [cycleGraph_edist_eq (by omega), Nat.cast_le]
          have haw_lt : a < w := Fin.lt_def.mpr (by rcases (hm1_iff w).mp hw with h | h <;> omega)
          have hsum := fin_sub_val_add_sub_val (Fin.ne_of_lt haw_lt)
          rcases (hm1_iff w).mp hw with hwm1 | hwm2
          · have hwa : (w - a).val = m - 1 - k := by
              rw [Fin.sub_val_of_le (Fin.le_def.mpr haw_lt.le)]; omega
            rw [hwa, show (a - w).val = 2 * m - (m - 1 - k) by omega]; omega
          · have hwa : (w - a).val = 2 * m - 2 - k := by
              rw [Fin.sub_val_of_le (Fin.le_def.mpr haw_lt.le)]; omega
            rw [hwa, show (a - w).val = k + 2 by omega]; omega
        have hlt : d + 1 ≤ d := Nat.cast_le.mp (ha_ge.trans (hcdm.trans_le hb_le))
        omega
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hpair hlt hcode
    · exact hpair hgt hcode.symm

/-- **Case 6 (`n = 14` or `16 ≤ n`)**:
`(cycleGraph n).locatingRainbowConnectionNumber = (n + 1) / 2`. -/
theorem thm1_case6 {n : ℕ} (hn : n = 14 ∨ 16 ≤ n) :
    (cycleGraph n).locatingRainbowConnectionNumber = ↑((n + 1) / 2) := by
  have hlo : (((n + 1) / 2 : ℕ) : ℕ∞) ≤ (cycleGraph n).locatingRainbowConnectionNumber := by
    have hcn := cn1_repaired (n := n) (by omega)
    have h1 := eq1 (cycleGraph n)
    have hne59 : ¬ (n = 5 ∨ n = 9) := by omega
    rw [hcn, ite_eq_right_iff.mpr fun h ↦ absurd h hne59, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
      at h1
    exact h1
  have hup : (cycleGraph n).locatingRainbowConnectionNumber ≤ ↑((n + 1) / 2) := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm7 : 7 ≤ m := by omega
      have hn2m : n = 2 * m := by omega
      have hhalf : (n + 1) / 2 = m := by omega
      subst hn2m
      rw [hhalf]
      exact (isKLocatingRainbowColored_iff.mpr
        ⟨case6EvenColoring m hm7, case6EvenColoring_isLocatingRainbowColoring m hm7⟩
        ).locatingRainbowConnectionNumber_le
    · have hm9 : 9 ≤ m + 1 := by omega
      have hn2m : n = 2 * (m + 1) - 1 := by omega
      have hhalf : (n + 1) / 2 = m + 1 := by omega
      subst hn2m
      rw [hhalf]
      exact (isKLocatingRainbowColored_iff.mpr
        ⟨case6OddColoring (m + 1) hm9,
          case6OddColoring_isLocatingRainbowColoring (m + 1) hm9⟩
        ).locatingRainbowConnectionNumber_le
  exact le_antisymm hup hlo

/-- **Theorem 6** (`advance.tex:110-124`, `\label{thm1}`):
complete determination of `(cycleGraph n).locatingRainbowConnectionNumber` for every `n ≥ 3`. -/
theorem thm1 {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).locatingRainbowConnectionNumber =
      if n ≤ 7 then 3
      else if n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 then ↑((n + 1) / 2 - 1)
      else ↑((n + 1) / 2) := by
  by_cases h7 : n ≤ 7
  · simp only [h7, ↓reduceIte]
    exact thm1_case1 hn h7
  · simp only [h7, ↓reduceIte]
    by_cases h8 : n = 8
    · subst h8
      simp [thm1_case2]
    · by_cases h9 : n = 9
      · subst h9
        simp [thm1_case3]
      · by_cases h10 : n = 10
        · subst h10
          simp [thm1_case4]
        · by_cases h5 : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15
          · have hcond : n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 := Or.inr h5
            simp only [hcond, ↓reduceIte]
            exact thm1_case5 h5
          · have hcond : ¬ (n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15) := by omega
            have h6 : n = 14 ∨ 16 ≤ n := by omega
            simp only [hcond, ↓reduceIte]
            exact thm1_case6 h6

end Papers.arxiv_2403_06004
