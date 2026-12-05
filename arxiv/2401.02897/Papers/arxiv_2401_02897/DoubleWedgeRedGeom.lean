module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Convex-Face Crossing Parity, Antipodal Outer Faces, and Splitting/Stabbing Geometry

This module proves the face-crossing parity/bound theorem (shared by Sections 7.1 and 7.2), the
antipodal outer-face classification and wall-endpoint identification of `A(B*)`, and the
splitting/stabbing line partition and coordinate-free stabbing identity for Section 7.1 of
*Robust Bichromatic Classification using Two Lines* (`arXiv:2401.02897`, `main.tex:873-942`).

## Main definitions

- `sigmaLeft`, `sigmaRight`: sign vectors of the `m + 1` left-wall and right-wall outer faces of
  `A(B*)` for slope-sorted blue dual lines `B*`.
- `isSplitLine`, `stabOrient`: coordinate-free splitting-line predicate and stabbing orientation
  for antipodal pair `j < m`.

## Main results

- `face_crossings_zero_or_two`: any non-vertical line avoiding all vertices of face `f` strictly
  crosses either `0` or `2` edges of `f`.
- `antipodal_sign_classification`: opposite realizable cells of `A(B*)` are antipodal outer faces.
- `eval_wall_order`, `wall_face_signs`: exact wall ordering, endpoints, and face sign vectors.
- `isSplitLine_unique`, `sum_splitCount_sq_le`: each red line splits a unique antipodal pair.
- `stabLine_not_neg_pos`, `stab_identity`: coordinate-free stabbing identity
  `stab + x_p + y_q = |R| - s`.
- `list_getD_eq`: safe `List.getD` in-bounds indexing helper shared across Section 7 modules.
-/

public section

namespace Papers.arxiv_2401_02897

/-- Helper: `l.getD i d = l[i]` whenever `i < l.length`. -/
theorem list_getD_eq {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Section 1: Convex-Face Line Crossing Parity and Bound (`0` or `2` Crossings) -/

/-- Helper: cyclic shift `(k + 1) % n` is a permutation of `List.range n`. -/
private lemma perm_map_succ_mod {α : Type*} (n : ℕ) (hn : 0 < n) (f : ℕ → α) :
    ((List.range n).map (fun k ↦ f ((k + 1) % n))).Perm ((List.range n).map f) := by
  have h1 : List.range n = List.range (n - 1) ++ [n - 1] := by
    have hs : (n - 1).succ = n := by omega
    rw [← List.range_succ, hs]
  have h2 : List.range n = 0 :: (List.range (n - 1)).map (· + 1) := by
    have hs : (n - 1).succ = n := by omega
    rw [← hs, List.range_succ_eq_map]
    simp [Nat.succ_eq_add_one]
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [List.map_append, List.map_singleton, List.map_cons, List.map_map]
  have hlast : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel hn, Nat.mod_self]
  rw [hlast]
  have hpre : (List.range (n - 1)).map (fun k ↦ f ((k + 1) % n)) =
      (List.range (n - 1)).map (f ∘ (· + 1)) := by
    apply List.map_congr_left
    intro k hk
    have hklt : k < n - 1 := List.mem_range.mp hk
    simp only [Function.comp_apply, Nat.mod_eq_of_lt (by omega : k + 1 < n)]
  rw [hpre]
  exact List.perm_append_singleton _ _

private lemma list_prod_map_mul {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map (fun x ↦ f x * g x)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]; ring

private lemma list_prod_ite_neg_one {α : Type*} (l : List α) (p : α → Bool) :
    (l.map (fun x ↦ if p x then (-1 : ℤ) else 1)).prod = (-1 : ℤ) ^ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.filter_cons, ih]
    cases hp : p a <;> simp [pow_succ, mul_comm]

private lemma even_cyclic_sign_flips {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ)
    (hnz : ∀ k < n, s k ≠ 0) :
    Even (((List.range n).filter (fun k ↦ decProp (s k * s ((k + 1) % n) < 0))).length) := by
  let sgn : ℕ → ℤ := fun k ↦ if 0 < s k then 1 else -1
  have hsgn_sq : ∀ k, sgn k * sgn k = 1 := fun k ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hstep : ∀ k ∈ List.range n,
      sgn k * sgn ((k + 1) % n) =
        if decProp (s k * s ((k + 1) % n) < 0) then (-1 : ℤ) else 1 := by
    intro k hk
    have hklt : k < n := List.mem_range.mp hk
    have hmod : (k + 1) % n < n := Nat.mod_lt _ hn
    have h1 := hnz k hklt
    have h2 := hnz ((k + 1) % n) hmod
    dsimp only [sgn]
    rcases lt_or_gt_of_ne h1 with ha | ha <;> rcases lt_or_gt_of_ne h2 with hb | hb
    · have hnn : ¬ s k * s ((k + 1) % n) < 0 := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg ha hb))
      simp [not_lt.mpr (le_of_lt ha), not_lt.mpr (le_of_lt hb), hnn]
    · have hneg : s k * s ((k + 1) % n) < 0 := mul_neg_of_neg_of_pos ha hb
      simp [not_lt.mpr (le_of_lt ha), hb, hneg]
    · have hneg : s k * s ((k + 1) % n) < 0 := mul_neg_of_pos_of_neg ha hb
      simp [ha, not_lt.mpr (le_of_lt hb), hneg]
    · have hnn : ¬ s k * s ((k + 1) % n) < 0 := not_lt.mpr (le_of_lt (mul_pos ha hb))
      simp [ha, hb, hnn]
  have hprod_eq : ((List.range n).map (fun k ↦ sgn k * sgn ((k + 1) % n))).prod =
      (-1 : ℤ) ^ ((List.range n).filter (fun k ↦ decProp (s k * s ((k + 1) % n) < 0))).length := by
    rw [List.map_congr_left hstep, list_prod_ite_neg_one]
  have hprod_one : ((List.range n).map (fun k ↦ sgn k * sgn ((k + 1) % n))).prod = 1 := by
    rw [list_prod_map_mul, (perm_map_succ_mod n hn sgn).prod_eq, ← list_prod_map_mul]
    have hall1 : ((List.range n).map (fun k ↦ sgn k * sgn k)) = List.replicate n (1 : ℤ) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _; simp [hsgn_sq]
    rw [hall1, List.prod_replicate, one_pow]
  have hpow : (-1 : ℤ) ^
      ((List.range n).filter (fun k ↦ decProp (s k * s ((k + 1) % n) < 0))).length = 1 :=
    hprod_eq.symm.trans hprod_one
  rcases Nat.even_or_odd
      ((List.range n).filter (fun k ↦ decProp (s k * s ((k + 1) % n) < 0))).length with hev | hodd
  · exact hev
  · exfalso
    rw [hodd.neg_one_pow] at hpow
    norm_num at hpow

/-- **Convex-Face Crossing Theorem** (used in both Section 7.1 and Section 7.2): any non-vertical
line `ℓ` avoiding all vertices of face `f` strictly crosses either `0` or `2` edges of `f`. -/
theorem face_crossings_zero_or_two {L : List (ℝ × ℝ)} {box : BoundingBox} {arr : Arrangement}
    {σ : ℕ → (Fin L.length → Bool)} (hinv : ArrInvWith L box arr σ) (hbox : box.Valid L)
    {f : ℕ} (hf : f < arr.faces.size) (ℓ : ℝ × ℝ)
    (hav : ∀ e ∈ arr.faces[f].edges,
      lineSign ℓ (getEdge arr e).pStart ≠ 0 ∧ lineSign ℓ (getEdge arr e).pEnd ≠ 0) :
    let cross := arr.faces[f].edges.filter
      (fun e ↦ decProp (lineSign ℓ (getEdge arr e).pStart * lineSign ℓ (getEdge arr e).pEnd < 0))
    cross.length = 0 ∨ cross.length = 2 := by
  dsimp only
  set es := arr.faces[f].edges
  set cross := es.filter
    (fun e ↦ decProp (lineSign ℓ (getEdge arr e).pStart * lineSign ℓ (getEdge arr e).pEnd < 0))
  have hne : es ≠ [] := hinv.face_edges_ne f hf
  have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
  have hcyc : CyclicEdges arr es := hinv.face_cyc f hf
  have heven : Even cross.length := by
    let s : ℕ → ℝ := fun k ↦ lineSign ℓ (getEdge arr (es.getD k 0)).pStart
    have hnz : ∀ k < es.length, s k ≠ 0 := fun k hk ↦ by
      dsimp only [s]
      rw [list_getD_eq es k 0 hk]
      exact (hav _ (List.getElem_mem hk)).1
    have hev_r := even_cyclic_sign_flips hpos s hnz
    have hlen_eq : cross.length =
        ((List.range es.length).filter
          (fun k ↦ decProp (s k * s ((k + 1) % es.length) < 0))).length := by
      have hes_eq : es = (List.range es.length).map (fun k ↦ es.getD k 0) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _
          simp only [List.getElem_map, List.getElem_range]
          exact (list_getD_eq es k 0 hk1).symm
      conv_lhs => rw [show cross = es.filter
        (fun e ↦ decProp (lineSign ℓ (getEdge arr e).pStart * lineSign ℓ (getEdge arr e).pEnd < 0))
        from rfl, hes_eq, List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro k hk
      have hklt : k < es.length := List.mem_range.mp hk
      have hmod : (k + 1) % es.length < es.length := Nat.mod_lt _ hpos
      dsimp only [Function.comp_apply, s]
      rw [list_getD_eq es k 0 hklt, list_getD_eq es ((k + 1) % es.length) 0 hmod, ← hcyc k hklt]
    rw [hlen_eq]
    exact hev_r
  have hle2 : cross.length ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ cross.length := by omega
    have hnd_cross : cross.Nodup := (hinv.face_edges_nodup f hf).filter _
    let e0 := cross[0]'(by omega)
    let e1 := cross[1]'(by omega)
    let e2 := cross[2]'(by omega)
    have hmem_es : ∀ e ∈ cross, e ∈ es := fun e he ↦ (List.mem_filter.mp he).1
    have hcr_of : ∀ e ∈ cross,
        (lineSign ℓ (getEdge arr e).pStart < 0 ∧ 0 < lineSign ℓ (getEdge arr e).pEnd) ∨
        (0 < lineSign ℓ (getEdge arr e).pStart ∧ lineSign ℓ (getEdge arr e).pEnd < 0) := by
      intro e he
      have hlt : lineSign ℓ (getEdge arr e).pStart * lineSign ℓ (getEdge arr e).pEnd < 0 :=
        (decProp_eq_true _).mp (List.mem_filter.mp he).2
      rcases lt_or_gt_of_ne (hav e (hmem_es e he)).1 with h1 | h1
      · exact Or.inl ⟨h1, by nlinarith⟩
      · exact Or.inr ⟨h1, by nlinarith⟩
    have hgeom : ∀ e ∈ es, EdgeGeom L box (σ f) (getEdge arr e) := fun e he ↦ by
      have hlt := hinv.face_edges_lt f hf e he
      have hown := hinv.face_edges_owner f hf e he
      rw [getEdge_eq arr hlt] at hown ⊢
      rw [← hown]; exact hinv.edge_geom e hlt
    let qOf : ℕ → ℝ × ℝ := fun e ↦ segCrossPt (getEdge arr e).pStart (getEdge arr e).pEnd ℓ
    have hq_spec : ∀ e ∈ cross,
        onOpenSeg (getEdge arr e).pStart (getEdge arr e).pEnd (qOf e) ∧
        lineSign ℓ (qOf e) = 0 ∧
        closedBox box (qOf e) ∧ InClosedCell L (σ f) (qOf e) := by
      intro e he
      have hsp := segCrossPt_spec (hcr_of e he)
      have hg := hgeom e (hmem_es e he)
      exact ⟨hsp.1, hsp.2, closedBox_of_onOpenSeg hg.start_box hg.end_box hsp.1,
        inClosedCell_of_onOpenSeg hg.start_cell hg.end_cell hsp.1⟩
    have htag_ne : ∀ ea ∈ cross, ∀ eb ∈ cross, ea ≠ eb →
        (getEdge arr ea).tag ≠ (getEdge arr eb).tag := by
      intro ea hea eb heb hne heq
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem (hmem_es ea hea)
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem (hmem_es eb heb)
      have hget : (es.map (fun e ↦ (getEdge arr e).tag))[ia]'(by simp [hia]) =
          (es.map (fun e ↦ (getEdge arr e).tag))[ib]'(by simp [hib]) := by simpa using heq
      have hiab := (List.Nodup.getElem_inj_iff (hinv.face_tags_nodup f hf)).mp hget
      exact hne (by congr 1)
    have hqx_ne : ∀ ea ∈ cross, ∀ eb ∈ cross, ea ≠ eb → (qOf ea).1 ≠ (qOf eb).1 := by
      intro ea hea eb heb hne hx
      have hqa := hq_spec ea hea
      have hqb := hq_spec eb heb
      have hq_eq : qOf ea = qOf eb := by
        ext
        · exact hx
        · have h1 := hqa.2.1; have h2 := hqb.2.1
          simp only [lineSign_eq_sub, affEval_eq_mul_add] at h1 h2; rw [hx] at h1; linarith
      have hor0 : orient2D (getEdge arr ea).pStart (getEdge arr ea).pEnd (qOf eb) = 0 := by
        rw [← hq_eq]
        obtain ⟨t, _, _, hpt⟩ := hqa.1
        rw [hpt]; simp only [orient2D_eq_det]; ring
      exact orient2D_mid_ne_zero (hgeom ea (hmem_es ea hea)) (hgeom eb (hmem_es eb heb))
        (htag_ne ea hea eb heb hne) hbox.hM hbox.hY hqb.1 hor0
    have hno_mid : ∀ ea ∈ cross, ∀ em ∈ cross, ∀ ec ∈ cross,
        (qOf ea).1 < (qOf em).1 → (qOf em).1 < (qOf ec).1 → False := by
      intro ea hea em hem ec hec h1 h2
      have hqa := hq_spec ea hea
      have hqm := hq_spec em hem
      have hqc := hq_spec ec hec
      have hor_a := orient2D_line_crossing hqm.1 hqm.2.1 hqa.2.1
      have hor_c := orient2D_line_crossing hqm.1 hqm.2.1 hqc.2.1
      have hnn_a := orient2D_nonneg_of_edgeGeom (hgeom em (hmem_es em hem)) hqa.2.2.1 hqa.2.2.2
      have hnn_c := orient2D_nonneg_of_edgeGeom (hgeom em (hmem_es em hem)) hqc.2.2.1 hqc.2.2.2
      rw [hor_a] at hnn_a
      rw [hor_c] at hnn_c
      rcases hcr_of em hem with ⟨hs, he⟩ | ⟨hs, he⟩ <;> nlinarith
    have he0m : e0 ∈ cross := List.getElem_mem (by omega)
    have he1m : e1 ∈ cross := List.getElem_mem (by omega)
    have he2m : e2 ∈ cross := List.getElem_mem (by omega)
    have hne01 : e0 ≠ e1 := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hnd_cross).mp h; omega
    have hne02 : e0 ≠ e2 := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hnd_cross).mp h; omega
    have hne12 : e1 ≠ e2 := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hnd_cross).mp h; omega
    rcases lt_or_gt_of_ne (hqx_ne e0 he0m e1 he1m hne01) with h01 | h10 <;>
    rcases lt_or_gt_of_ne (hqx_ne e0 he0m e2 he2m hne02) with h02 | h20 <;>
    rcases lt_or_gt_of_ne (hqx_ne e1 he1m e2 he2m hne12) with h12 | h21
    · exact hno_mid e0 he0m e1 he1m e2 he2m h01 h12
    · exact hno_mid e0 he0m e2 he2m e1 he1m h02 h21
    · linarith
    · exact hno_mid e2 he2m e0 he0m e1 he1m h20 h01
    · exact hno_mid e1 he1m e0 he0m e2 he2m h10 h02
    · linarith
    · exact hno_mid e1 he1m e2 he2m e0 he0m h12 h20
    · exact hno_mid e2 he2m e1 he1m e0 he0m h21 h10
  obtain ⟨r, hr⟩ := heven
  omega

/-! ### Section 2: Antipodal Outer-Face Sign Vectors and Wall Identification -/

/-- Canonical sign vector of the `j`-th left-wall outer face of `A(B*)` (for slope-sorted `B*`):
above lines `j, ..., m - 1` and below lines `0, ..., j - 1`. -/
@[expose]
def sigmaLeft (m j : ℕ) : Fin m → Bool := fun i ↦ decide (j ≤ i.1)

/-- Entry formula for `sigmaLeft`. -/
theorem sigmaLeft_apply (m j : ℕ) (i : Fin m) : sigmaLeft m j i = decide (j ≤ i.1) := rfl

/-- Canonical sign vector of the `j`-th right-wall outer face of `A(B*)` (for slope-sorted `B*`):
above lines `0, ..., j - 1` and below lines `j, ..., m - 1`. -/
@[expose]
def sigmaRight (m j : ℕ) : Fin m → Bool := fun i ↦ decide (i.1 < j)

/-- Entry formula for `sigmaRight`. -/
theorem sigmaRight_apply (m j : ℕ) (i : Fin m) : sigmaRight m j i = decide (i.1 < j) := rfl

/-- `sigmaRight m j` is the exact bitwise complement of `sigmaLeft m j`. -/
theorem sigmaRight_eq_not_sigmaLeft (m j : ℕ) (i : Fin m) :
    sigmaRight m j i = !(sigmaLeft m j i) := by
  simp only [sigmaLeft, sigmaRight]
  by_cases h : i.1 < j
  · have h2 : ¬ j ≤ i.1 := by omega
    simp [h, h2]
  · have h2 : j ≤ i.1 := by omega
    simp [h, h2]

/-- Two strictly opposite realizable open cells of `A(B*)` (where `B*` has strictly increasing
slopes and `0 < B*.length`) must be an antipodal outer-face pair `{sigmaLeft m j, sigmaRight m j}`
for some `j < B*.length`. -/
theorem antipodal_sign_classification {Bstar : List (ℝ × ℝ)} (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    {σ₁ σ₂ : Fin Bstar.length → Bool} {q₁ q₂ : ℝ × ℝ}
    (h1 : InCell Bstar σ₁ q₁) (h2 : InCell Bstar σ₂ q₂)
    (hopp : ∀ i : Fin Bstar.length, σ₂ i = !σ₁ i) :
    ∃ j < Bstar.length,
      (σ₁ = sigmaLeft Bstar.length j ∧ σ₂ = sigmaRight Bstar.length j) ∨
      (σ₁ = sigmaRight Bstar.length j ∧ σ₂ = sigmaLeft Bstar.length j) := by
  have hdec_imp : ∀ a b : Fin Bstar.length, a.1 < b.1 →
      σ₁ a = true → σ₁ b = false → q₂.1 < q₁.1 := by
    intro a b hab ha hb
    have h1a := h1 a; have h1b := h1 b
    have h2a := h2 a; have h2b := h2 b
    rw [hopp a] at h2a; rw [hopp b] at h2b
    simp only [ha, hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      affEval_eq_mul_add] at h1a h1b h2a h2b
    have hsl := hsort a b hab
    nlinarith
  have hinc_imp : ∀ c d : Fin Bstar.length, c.1 < d.1 →
      σ₁ c = false → σ₁ d = true → q₁.1 < q₂.1 := by
    intro c d hcd hc hd
    have h1c := h1 c; have h1d := h1 d
    have h2c := h2 c; have h2d := h2 d
    rw [hopp c] at h2c; rw [hopp d] at h2d
    simp only [hc, hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      affEval_eq_mul_add] at h1c h1d h2c h2d
    have hsl := hsort c d hcd
    nlinarith
  by_cases hmono_inc : ∀ a b : Fin Bstar.length, a.1 < b.1 → σ₁ a = true → σ₁ b = true
  · by_cases hall_false : ∀ i : Fin Bstar.length, σ₁ i = false
    · refine ⟨0, hm, Or.inr ⟨?_, ?_⟩⟩
      · funext i; simp [sigmaRight, hall_false i]
      · funext i; rw [hopp i, hall_false i]; simp [sigmaLeft]
    · push Not at hall_false
      have hex_nat : ∃ k, ∃ hk : k < Bstar.length, σ₁ ⟨k, hk⟩ = true := by
        obtain ⟨i, hi⟩ := hall_false
        exact ⟨i.1, i.2, Bool.eq_true_of_not_eq_false hi⟩
      classical
      let j := Nat.find hex_nat
      obtain ⟨hj_lt, hj_true⟩ := Nat.find_spec hex_nat
      have hσ1 : σ₁ = sigmaLeft Bstar.length j := by
        funext i
        simp only [sigmaLeft]
        by_cases hji : j ≤ i.1
        · simp only [hji, decide_true]
          rcases eq_or_lt_of_le hji with heq | hlt
          · have hfi : i = ⟨j, hj_lt⟩ := Fin.ext heq.symm
            rw [hfi]; exact hj_true
          · exact hmono_inc ⟨j, hj_lt⟩ i hlt hj_true
        · simp only [hji, decide_false]
          have hlt : i.1 < j := by omega
          have hnot := Nat.find_min hex_nat hlt
          push Not at hnot
          exact Bool.eq_false_iff.mpr (hnot i.2)
      refine ⟨j, hj_lt, Or.inl ⟨hσ1, ?_⟩⟩
      funext i; rw [hopp i, hσ1, sigmaRight_eq_not_sigmaLeft]
  · push Not at hmono_inc
    obtain ⟨a, b, hab, ha_t, hb_f⟩ := hmono_inc
    have hq21 : q₂.1 < q₁.1 := hdec_imp a b hab ha_t (Bool.eq_false_iff.mpr hb_f)
    have hmono_dec : ∀ c d : Fin Bstar.length, c.1 < d.1 → σ₁ c = false → σ₁ d = false := by
      intro c d hcd hc_f
      by_contra hd_nf
      have hd_t : σ₁ d = true := Bool.eq_true_of_not_eq_false hd_nf
      linarith [hinc_imp c d hcd hc_f hd_t]
    have hex_nat : ∃ k, ∃ hk : k < Bstar.length, σ₁ ⟨k, hk⟩ = false :=
      ⟨b.1, b.2, Bool.eq_false_iff.mpr hb_f⟩
    classical
    let j := Nat.find hex_nat
    obtain ⟨hj_lt, hj_false⟩ := Nat.find_spec hex_nat
    have hσ1 : σ₁ = sigmaRight Bstar.length j := by
      funext i
      simp only [sigmaRight]
      by_cases hij : i.1 < j
      · simp only [hij, decide_true]
        have hnot := Nat.find_min hex_nat hij
        push Not at hnot
        exact Bool.eq_true_of_not_eq_false (hnot i.2)
      · simp only [hij, decide_false]
        rcases eq_or_lt_of_le (show j ≤ i.1 by omega) with heq | hlt
        · have hfi : i = ⟨j, hj_lt⟩ := Fin.ext heq.symm
          rw [hfi]; exact hj_false
        · exact hmono_dec ⟨j, hj_lt⟩ i hlt hj_false
    refine ⟨j, hj_lt, Or.inr ⟨hσ1, ?_⟩⟩
    funext i; rw [hopp i, hσ1, sigmaRight_eq_not_sigmaLeft, Bool.not_not]

private lemma strictDec_eq_of_subset {a b : List ℝ} (hlen : a.length = b.length)
    (ha : a.Pairwise (· > ·)) (hb : b.Pairwise (· > ·)) (hsub : ∀ x ∈ a, x ∈ b) :
    a = b := by
  have hnd_a : a.Nodup := ha.imp (fun h ↦ ne_of_gt h)
  have hnd_b : b.Nodup := hb.imp (fun h ↦ ne_of_gt h)
  have hfin_eq : a.toFinset = b.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hsub x hx
    · rw [List.toFinset_card_of_nodup hnd_a, List.toFinset_card_of_nodup hnd_b, hlen]
  have hperm : a.Perm b := by
    rw [List.perm_ext_iff_of_nodup hnd_a hnd_b]
    intro x
    have := Finset.ext_iff.mp hfin_eq x
    simpa [List.mem_toFinset] using this
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) ha hb

private lemma strictInc_eq_of_subset {a b : List ℝ} (hlen : a.length = b.length)
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (hsub : ∀ x ∈ a, x ∈ b) :
    a = b := by
  have hnd_a : a.Nodup := ha.imp (fun h ↦ ne_of_lt h)
  have hnd_b : b.Nodup := hb.imp (fun h ↦ ne_of_lt h)
  have hfin_eq : a.toFinset = b.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hsub x hx
    · rw [List.toFinset_card_of_nodup hnd_a, List.toFinset_card_of_nodup hnd_b, hlen]
  have hperm : a.Perm b := by
    rw [List.perm_ext_iff_of_nodup hnd_a hnd_b]
    intro x
    have := Finset.ext_iff.mp hfin_eq x
    simpa [List.mem_toFinset] using this
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) ha hb

/-- At `x = -box.M` (resp. `x = +box.M`), two lines with `l₁.1 < l₂.1` whose intersection lies in
`(-box.M, box.M)` satisfy `affEval l₂ (-M) < affEval l₁ (-M)` and
`affEval l₁ M < affEval l₂ M`. -/
theorem eval_wall_order {L : List (ℝ × ℝ)} {box : BoundingBox} (hbox : box.Valid L)
    {i j : Fin L.length} (hsl : L[i].1 < L[j].1) :
    affEval L[j] (-box.M) < affEval L[i] (-box.M) ∧
    affEval L[i] box.M < affEval L[j] box.M := by
  have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hsl
  have hinter := abs_lt.mp (hbox.hinter i j hne)
  have hdiff_ne : L[i].1 - L[j].1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hsl)
  set xij := (L[j].2 - L[i].2) / (L[i].1 - L[j].1)
  have hfact : ∀ x : ℝ, affEval L[j] x - affEval L[i] x = (L[j].1 - L[i].1) * (x - xij) := by
    intro x; simp only [affEval_eq_mul_add]; dsimp only [xij]; field_simp [hdiff_ne]; ring
  constructor
  · have h := hfact (-box.M)
    have hneg : (L[j].1 - L[i].1) * (-box.M - xij) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith [hinter.1])
    linarith
  · have h := hfact box.M
    have hpos : 0 < (L[j].1 - L[i].1) * (box.M - xij) :=
      mul_pos (by linarith) (by linarith [hinter.2])
    linarith

/-- **Wall Face Identification**: for slope-sorted `B*`, the `j`-th left-wall edge bounds the face
with sign vector `sigmaLeft m j` and the `j`-th right-wall edge bounds the face with sign vector
`sigmaRight m j`, with exact `y`-endpoints matching `affEval B*[i] (±box.M)`. -/
theorem wall_face_signs {Bstar : List (ℝ × ℝ)} {box : BoundingBox} {arrB : Arrangement}
    {σB : ℕ → (Fin Bstar.length → Bool)} (hinv : ArrInvWith Bstar box arrB σB)
    (hbox : box.Valid Bstar)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1) :
    (∀ (j : ℕ) (hj : j ≤ Bstar.length),
      let eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
      σB (getEdge arrB eL).face = sigmaLeft Bstar.length j ∧
      (∀ hj' : j < Bstar.length,
        (getEdge arrB eL).pEnd = (-box.M, affEval Bstar[j] (-box.M))) ∧
      (∀ hj0 : 0 < j,
        (getEdge arrB eL).pStart = (-box.M, affEval (Bstar[j - 1]'(by omega)) (-box.M)))) ∧
    (∀ (j : ℕ) (hj : j ≤ Bstar.length),
      let eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
      σB (getEdge arrB eR).face = sigmaRight Bstar.length j ∧
      (∀ hj' : j < Bstar.length,
        (getEdge arrB eR).pEnd = (box.M, affEval Bstar[j] box.M)) ∧
      (∀ hj0 : 0 < j,
        (getEdge arrB eR).pStart = (box.M, affEval (Bstar[j - 1]'(by omega)) box.M))) := by
  let m := Bstar.length
  have hL_dir : ∀ (k : ℕ) (hk : k ≤ m),
      let e := arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega)
      (getEdge arrB e).pStart.1 = -box.M ∧ (getEdge arrB e).pEnd.1 = -box.M ∧
      (getEdge arrB e).pEnd.2 < (getEdge arrB e).pStart.2 := by
    intro k hk
    have hk' : k < arrB.leftWall.length := by rw [hinv.leftWall_len]; omega
    obtain ⟨hlt, htag⟩ := hinv.leftWall_ok.mem_ok (arrB.leftWall[k]'hk') (List.getElem_mem hk')
    have hd := (edgeDirOK_of_wall_left htag).mp (hinv.edge_geom _ hlt).dir
    simpa [getEdge_eq arrB hlt] using hd
  have hL_dec_all : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b →
      (getEdge arrB (arrB.leftWall[b]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 <
      (getEdge arrB (arrB.leftWall[a]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 := by
    intro a b ha
    have hstep : ∀ k (hk : k + 1 ≤ m),
        (getEdge arrB (arrB.leftWall[k + 1]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 <
        (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 := by
      intro k hk
      have hch := hinv.leftWall_ok.chain k (by rw [hinv.leftWall_len]; omega)
      have hd := (hL_dir (k + 1) hk).2.2
      rw [← congrArg Prod.snd hch] at hd; exact hd
    induction b with
    | zero => intro _ hab; omega
    | succ b' ih =>
      intro hb hab
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hstep a (by omega)
      · exact lt_trans (hstep b' (by omega)) (ih (by omega) hlt)
  let ysL : List ℝ := (List.range m).map (fun k ↦
    (getEdge arrB (arrB.leftWall.getD k 0)).pEnd.2)
  let vsL : List ℝ := (List.range m).map (fun i ↦
    affEval (Bstar.getD i (0, 0)) (-box.M))
  have hysL_eq : ysL = vsL := by
    refine (strictDec_eq_of_subset (a := vsL) (b := ysL) (by simp [vsL, ysL]) ?_ ?_ ?_).symm
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [vsL, List.length_map, List.length_range] at ha hb
      simp only [vsL, List.getElem_map, List.getElem_range]
      rw [list_getD_eq Bstar a (0, 0) ha, list_getD_eq Bstar b (0, 0) hb]
      exact (eval_wall_order hbox (hsort ⟨a, ha⟩ ⟨b, hb⟩ hab)).1
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [ysL, List.length_map, List.length_range] at ha hb
      simp only [ysL, List.getElem_map, List.getElem_range]
      have ha' : a < arrB.leftWall.length := by rw [hinv.leftWall_len]; omega
      have hb' : b < arrB.leftWall.length := by rw [hinv.leftWall_len]; omega
      rw [list_getD_eq arrB.leftWall a 0 ha', list_getD_eq arrB.leftWall b 0 hb']
      exact hL_dec_all a b ha hb hab
    · intro v hv
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hv
      have hi : i < m := List.mem_range.mp hi_r
      rw [list_getD_eq Bstar i (0, 0) hi]
      have hvy := abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem hi)
        (by rw [abs_neg, abs_of_pos (by linarith [hbox.hM])]))
      have hex_k : ∃ k, ∃ hk : k ≤ m,
          (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 ≤
            affEval Bstar[i] (-box.M) ∧
          affEval Bstar[i] (-box.M) <
            (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pStart.2 := by
        have hdown : ∀ d r (hr : r + d = m),
            affEval Bstar[i] (-box.M) <
              (getEdge arrB (arrB.leftWall[r]'(by rw [hinv.leftWall_len]; omega))).pStart.2 →
            ∃ k, ∃ hk : k ≤ m,
              (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 ≤
                affEval Bstar[i] (-box.M) ∧
              affEval Bstar[i] (-box.M) <
                (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pStart.2 := by
          intro d
          induction d with
          | zero =>
            intro r hr hlt
            have hrm : r = m := by omega
            refine ⟨m, le_rfl, ?_, by simpa [hrm] using hlt⟩
            have hlast := congrArg Prod.snd hinv.leftWall_ok.last_end
            have hsub : arrB.leftWall.length - 1 = m := by rw [hinv.leftWall_len]; omega
            simp only [hsub] at hlast
            linarith [hvy.1]
          | succ d ih =>
            intro r hr hlt
            by_cases hle :
                (getEdge arrB (arrB.leftWall[r]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 ≤
                  affEval Bstar[i] (-box.M)
            · exact ⟨r, by omega, hle, hlt⟩
            · push Not at hle
              have hch := congrArg Prod.snd (hinv.leftWall_ok.chain r
                (by rw [hinv.leftWall_len]; omega))
              exact ih (r + 1) (by omega) (by linarith)
        refine hdown m 0 (by omega) ?_
        have h0 := congrArg Prod.snd hinv.leftWall_ok.first_start
        dsimp only at h0; linarith [hvy.2]
      obtain ⟨k, hk, hle_k, hlt_k⟩ := hex_k
      have heq_k : (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 =
          affEval Bstar[i] (-box.M) := by
        by_contra hne
        have hgt_k :
            (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pEnd.2 <
              affEval Bstar[i] (-box.M) := lt_of_le_of_ne hle_k hne
        let e := arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega)
        obtain ⟨hlt_e, htag_e⟩ := hinv.leftWall_ok.mem_ok e (List.getElem_mem _)
        have hdir_k := hL_dir k hk
        let t : ℝ := ((getEdge arrB e).pStart.2 - affEval Bstar[i] (-box.M)) /
          ((getEdge arrB e).pStart.2 - (getEdge arrB e).pEnd.2)
        have hden : 0 < (getEdge arrB e).pStart.2 - (getEdge arrB e).pEnd.2 := by
          linarith [hdir_k.2.2]
        have ht0 : 0 < t := div_pos (by linarith) hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
        have hon : onOpenSeg (arrB.edges[e]'hlt_e).pStart (arrB.edges[e]'hlt_e).pEnd
            (-box.M, affEval Bstar[i] (-box.M)) := by
          refine ⟨t, ht0, ht1, ?_⟩
          rw [← getEdge_eq arrB hlt_e]
          dsimp only at hdir_k
          ext
          · dsimp only; rw [hdir_k.1, hdir_k.2.1]; ring
          · dsimp only [t]; field_simp [ne_of_gt hden]; ring
        have hstr := (hinv.edge_geom e hlt_e).interior_strict _ hon
        rw [htag_e] at hstr
        have hcell := hstr.2 ⟨i, hi⟩
        cases hσ : σB (arrB.edges[e]'hlt_e).face ⟨i, hi⟩ <;>
          (rw [hσ] at hcell; dsimp only at hcell; exact lt_irrefl _ hcell)
      have hk_lt : k < m := by
        by_contra hge
        have hkm : k = m := by omega
        have hlast := congrArg Prod.snd hinv.leftWall_ok.last_end
        have hsub : arrB.leftWall.length - 1 = m := by rw [hinv.leftWall_len]; omega
        simp only [hsub] at hlast
        simp only [hkm] at heq_k
        linarith [hvy.1]
      rw [← heq_k]
      refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, ?_⟩
      have hk' : k < arrB.leftWall.length := by rw [hinv.leftWall_len]; omega
      rw [list_getD_eq arrB.leftWall k 0 hk']
  have hL_end : ∀ (k : ℕ) (hk : k < m),
      (getEdge arrB (arrB.leftWall[k]'(by rw [hinv.leftWall_len]; omega))).pEnd =
        (-box.M, affEval Bstar[k] (-box.M)) := by
    intro k hk
    have hget : ysL[k]'(by simp [ysL, hk]) = vsL[k]'(by simp [vsL, hk]) := by
      simp only [hysL_eq]
    simp only [ysL, vsL, List.getElem_map, List.getElem_range] at hget
    have hk' : k < arrB.leftWall.length := by rw [hinv.leftWall_len]; omega
    rw [list_getD_eq arrB.leftWall k 0 hk', list_getD_eq Bstar k (0, 0) hk] at hget
    exact Prod.ext (hL_dir k (by omega)).2.1 hget
  have hR_dir : ∀ (k : ℕ) (hk : k ≤ m),
      let e := arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega)
      (getEdge arrB e).pStart.1 = box.M ∧ (getEdge arrB e).pEnd.1 = box.M ∧
      (getEdge arrB e).pStart.2 < (getEdge arrB e).pEnd.2 := by
    intro k hk
    have hk' : k < arrB.rightWall.length := by rw [hinv.rightWall_len]; omega
    obtain ⟨hlt, htag⟩ := hinv.rightWall_ok.mem_ok (arrB.rightWall[k]'hk') (List.getElem_mem hk')
    have hd := (edgeDirOK_of_wall_right htag).mp (hinv.edge_geom _ hlt).dir
    simpa [getEdge_eq arrB hlt] using hd
  have hR_inc_all : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a < b →
      (getEdge arrB (arrB.rightWall[a]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 <
      (getEdge arrB (arrB.rightWall[b]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 := by
    intro a b ha
    have hstep : ∀ k (hk : k + 1 ≤ m),
        (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 <
        (getEdge arrB (arrB.rightWall[k + 1]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 := by
      intro k hk
      have hch := hinv.rightWall_ok.chain k (by rw [hinv.rightWall_len]; omega)
      have hd := (hR_dir (k + 1) hk).2.2
      rw [← congrArg Prod.snd hch] at hd; exact hd
    induction b with
    | zero => intro _ hab; omega
    | succ b' ih =>
      intro hb hab
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hstep a (by omega)
      · exact lt_trans (ih (by omega) hlt) (hstep b' (by omega))
  let ysR : List ℝ := (List.range m).map (fun k ↦
    (getEdge arrB (arrB.rightWall.getD k 0)).pEnd.2)
  let vsR : List ℝ := (List.range m).map (fun i ↦
    affEval (Bstar.getD i (0, 0)) box.M)
  have hysR_eq : ysR = vsR := by
    refine (strictInc_eq_of_subset (a := vsR) (b := ysR) (by simp [vsR, ysR]) ?_ ?_ ?_).symm
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [vsR, List.length_map, List.length_range] at ha hb
      simp only [vsR, List.getElem_map, List.getElem_range]
      rw [list_getD_eq Bstar a (0, 0) ha, list_getD_eq Bstar b (0, 0) hb]
      exact (eval_wall_order hbox (hsort ⟨a, ha⟩ ⟨b, hb⟩ hab)).2
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [ysR, List.length_map, List.length_range] at ha hb
      simp only [ysR, List.getElem_map, List.getElem_range]
      have ha' : a < arrB.rightWall.length := by rw [hinv.rightWall_len]; omega
      have hb' : b < arrB.rightWall.length := by rw [hinv.rightWall_len]; omega
      rw [list_getD_eq arrB.rightWall a 0 ha', list_getD_eq arrB.rightWall b 0 hb']
      exact hR_inc_all a b ha hb hab
    · intro v hv
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hv
      have hi : i < m := List.mem_range.mp hi_r
      rw [list_getD_eq Bstar i (0, 0) hi]
      have hvy := abs_lt.mp (hbox.eval_abs_lt (List.getElem_mem hi)
        (by rw [abs_of_pos (by linarith [hbox.hM])]))
      have hex_k : ∃ k, ∃ hk : k ≤ m,
          (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pStart.2 <
            affEval Bstar[i] box.M ∧
          affEval Bstar[i] box.M ≤
            (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 := by
        have hdown : ∀ d r (hr : r + d = m),
            (getEdge arrB (arrB.rightWall[r]'(by rw [hinv.rightWall_len]; omega))).pStart.2 <
              affEval Bstar[i] box.M →
            ∃ k, ∃ hk : k ≤ m,
              (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pStart.2 <
                affEval Bstar[i] box.M ∧
              affEval Bstar[i] box.M ≤
                (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 := by
          intro d
          induction d with
          | zero =>
            intro r hr hlt
            have hrm : r = m := by omega
            refine ⟨m, le_rfl, by simpa [hrm] using hlt, ?_⟩
            have hlast := congrArg Prod.snd hinv.rightWall_ok.last_end
            have hsub : arrB.rightWall.length - 1 = m := by rw [hinv.rightWall_len]; omega
            simp only [hsub] at hlast
            linarith [hvy.2]
          | succ d ih =>
            intro r hr hlt
            by_cases hle :
                affEval Bstar[i] box.M ≤
                  (getEdge arrB (arrB.rightWall[r]'(by rw [hinv.rightWall_len]; omega))).pEnd.2
            · exact ⟨r, by omega, hlt, hle⟩
            · push Not at hle
              have hch := congrArg Prod.snd (hinv.rightWall_ok.chain r
                (by rw [hinv.rightWall_len]; omega))
              exact ih (r + 1) (by omega) (by linarith)
        refine hdown m 0 (by omega) ?_
        have h0 := congrArg Prod.snd hinv.rightWall_ok.first_start
        dsimp only at h0; linarith [hvy.1]
      obtain ⟨k, hk, hlt_k, hle_k⟩ := hex_k
      have heq_k : (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 =
          affEval Bstar[i] box.M := by
        by_contra hne
        have hlt2 : affEval Bstar[i] box.M <
            (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pEnd.2 :=
          lt_of_le_of_ne hle_k (Ne.symm hne)
        let e := arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega)
        obtain ⟨hlt_e, htag_e⟩ := hinv.rightWall_ok.mem_ok e (List.getElem_mem _)
        have hdir_k := hR_dir k hk
        let t : ℝ := (affEval Bstar[i] box.M - (getEdge arrB e).pStart.2) /
          ((getEdge arrB e).pEnd.2 - (getEdge arrB e).pStart.2)
        have hden : 0 < (getEdge arrB e).pEnd.2 - (getEdge arrB e).pStart.2 := by
          linarith [hdir_k.2.2]
        have ht0 : 0 < t := div_pos (by linarith) hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
        have hon : onOpenSeg (arrB.edges[e]'hlt_e).pStart (arrB.edges[e]'hlt_e).pEnd
            (box.M, affEval Bstar[i] box.M) := by
          refine ⟨t, ht0, ht1, ?_⟩
          rw [← getEdge_eq arrB hlt_e]
          dsimp only at hdir_k
          ext
          · dsimp only; rw [hdir_k.1, hdir_k.2.1]; ring
          · dsimp only [t]; field_simp [ne_of_gt hden]; ring
        have hstr := (hinv.edge_geom e hlt_e).interior_strict _ hon
        rw [htag_e] at hstr
        have hcell := hstr.2 ⟨i, hi⟩
        cases hσ : σB (arrB.edges[e]'hlt_e).face ⟨i, hi⟩ <;>
          (rw [hσ] at hcell; dsimp only at hcell; exact lt_irrefl _ hcell)
      have hk_lt : k < m := by
        by_contra hge
        have hkm : k = m := by omega
        have hlast := congrArg Prod.snd hinv.rightWall_ok.last_end
        have hsub : arrB.rightWall.length - 1 = m := by rw [hinv.rightWall_len]; omega
        simp only [hsub] at hlast
        simp only [hkm] at heq_k
        linarith [hvy.2]
      rw [← heq_k]
      refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, ?_⟩
      have hk' : k < arrB.rightWall.length := by rw [hinv.rightWall_len]; omega
      rw [list_getD_eq arrB.rightWall k 0 hk']
  have hR_end : ∀ (k : ℕ) (hk : k < m),
      (getEdge arrB (arrB.rightWall[k]'(by rw [hinv.rightWall_len]; omega))).pEnd =
        (box.M, affEval Bstar[k] box.M) := by
    intro k hk
    have hget : ysR[k]'(by simp [ysR, hk]) = vsR[k]'(by simp [vsR, hk]) := by
      simp only [hysR_eq]
    simp only [ysR, vsR, List.getElem_map, List.getElem_range] at hget
    have hk' : k < arrB.rightWall.length := by rw [hinv.rightWall_len]; omega
    rw [list_getD_eq arrB.rightWall k 0 hk', list_getD_eq Bstar k (0, 0) hk] at hget
    exact Prod.ext (hR_dir k (by omega)).2.1 hget
  constructor
  · intro j hj
    dsimp only
    let eL := arrB.leftWall[j]'(by rw [hinv.leftWall_len]; omega)
    have hstart : ∀ hj0 : 0 < j,
        (getEdge arrB eL).pStart = (-box.M, affEval (Bstar[j - 1]'(by omega)) (-box.M)) := by
      intro hj0
      have hch := hinv.leftWall_ok.chain (j - 1) (by rw [hinv.leftWall_len]; omega)
      have hsub : j - 1 + 1 = j := by omega
      simp only [hsub] at hch
      rw [← hch]; exact hL_end (j - 1) (by omega)
    refine ⟨?_, fun hj' ↦ hL_end j hj', hstart⟩
    obtain ⟨hlt, htag⟩ := hinv.leftWall_ok.mem_ok eL (List.getElem_mem _)
    let mid : ℝ × ℝ := segLerp (getEdge arrB eL).pStart (getEdge arrB eL).pEnd (1 / 2)
    have hon : onOpenSeg (arrB.edges[eL]'hlt).pStart (arrB.edges[eL]'hlt).pEnd mid := by
      rw [← getEdge_eq arrB hlt]
      exact ⟨1 / 2, by norm_num, by norm_num, by simp [mid, segLerp_eq_mk]⟩
    have hstr := (hinv.edge_geom eL hlt).interior_strict mid hon
    rw [htag] at hstr
    have hcell := hstr.2
    have hmid1 : mid.1 = -box.M := by
      have hd := hL_dir j hj; simp only [mid, segLerp_eq_mk]; rw [hd.1, hd.2.1]; ring
    have hmid_lo : (getEdge arrB eL).pEnd.2 < mid.2 := by
      have hd := hL_dir j hj; simp only [mid, segLerp_eq_mk]; linarith [hd.2.2]
    have hmid_hi : mid.2 < (getEdge arrB eL).pStart.2 := by
      have hd := hL_dir j hj; simp only [mid, segLerp_eq_mk]; linarith [hd.2.2]
    funext i
    simp only [sigmaLeft]
    have hci := hcell i
    rw [hmid1] at hci
    rw [getEdge_eq arrB hlt]
    by_cases hji : j ≤ i.1
    · simp only [hji, decide_true]
      have hle_end : affEval Bstar[i] (-box.M) ≤ (getEdge arrB eL).pEnd.2 := by
        have hj' : j < m := by omega
        rw [congrArg Prod.snd (hL_end j hj')]
        rcases eq_or_lt_of_le hji with heq | hlt_ji
        · have hfi : i = ⟨j, hj'⟩ := Fin.ext heq.symm
          rw [hfi]; exact le_rfl
        · exact le_of_lt (eval_wall_order hbox (hsort ⟨j, hj'⟩ i hlt_ji)).1
      cases hσ : σB (arrB.edges[eL]'hlt).face i with
      | false =>
        exfalso; rw [hσ] at hci
        simp only [Bool.false_eq_true, ↓reduceIte] at hci; linarith
      | true => rfl
    · simp only [hji, decide_false]
      have hj0 : 0 < j := by omega
      have hge_start : (getEdge arrB eL).pStart.2 ≤ affEval Bstar[i] (-box.M) := by
        rw [congrArg Prod.snd (hstart hj0)]
        rcases eq_or_lt_of_le (show i.1 ≤ j - 1 by omega) with heq | hlt_ij
        · have hfi : i = ⟨j - 1, by omega⟩ := Fin.ext heq
          rw [hfi]; exact le_rfl
        · exact le_of_lt (eval_wall_order hbox (hsort i ⟨j - 1, by omega⟩ hlt_ij)).1
      cases hσ : σB (arrB.edges[eL]'hlt).face i with
      | false => rfl
      | true =>
        exfalso; rw [hσ] at hci
        simp only [↓reduceIte] at hci; linarith
  · intro j hj
    dsimp only
    let eR := arrB.rightWall[j]'(by rw [hinv.rightWall_len]; omega)
    have hstart : ∀ hj0 : 0 < j,
        (getEdge arrB eR).pStart = (box.M, affEval (Bstar[j - 1]'(by omega)) box.M) := by
      intro hj0
      have hch := hinv.rightWall_ok.chain (j - 1) (by rw [hinv.rightWall_len]; omega)
      have hsub : j - 1 + 1 = j := by omega
      simp only [hsub] at hch
      rw [← hch]; exact hR_end (j - 1) (by omega)
    refine ⟨?_, fun hj' ↦ hR_end j hj', hstart⟩
    obtain ⟨hlt, htag⟩ := hinv.rightWall_ok.mem_ok eR (List.getElem_mem _)
    let mid : ℝ × ℝ := segLerp (getEdge arrB eR).pStart (getEdge arrB eR).pEnd (1 / 2)
    have hon : onOpenSeg (arrB.edges[eR]'hlt).pStart (arrB.edges[eR]'hlt).pEnd mid := by
      rw [← getEdge_eq arrB hlt]
      exact ⟨1 / 2, by norm_num, by norm_num, by simp [mid, segLerp_eq_mk]⟩
    have hstr := (hinv.edge_geom eR hlt).interior_strict mid hon
    rw [htag] at hstr
    have hcell := hstr.2
    have hmid1 : mid.1 = box.M := by
      have hd := hR_dir j hj; simp only [mid, segLerp_eq_mk]; rw [hd.1, hd.2.1]; ring
    have hmid_lo : (getEdge arrB eR).pStart.2 < mid.2 := by
      have hd := hR_dir j hj; simp only [mid, segLerp_eq_mk]; linarith [hd.2.2]
    have hmid_hi : mid.2 < (getEdge arrB eR).pEnd.2 := by
      have hd := hR_dir j hj; simp only [mid, segLerp_eq_mk]; linarith [hd.2.2]
    funext i
    simp only [sigmaRight]
    have hci := hcell i
    rw [hmid1] at hci
    rw [getEdge_eq arrB hlt]
    by_cases hij : i.1 < j
    · simp only [hij, decide_true]
      have hj0 : 0 < j := by omega
      have hle_start : affEval Bstar[i] box.M ≤ (getEdge arrB eR).pStart.2 := by
        rw [congrArg Prod.snd (hstart hj0)]
        rcases eq_or_lt_of_le (show i.1 ≤ j - 1 by omega) with heq | hlt_ij
        · have hfi : i = ⟨j - 1, by omega⟩ := Fin.ext heq
          rw [hfi]; exact le_rfl
        · exact le_of_lt (eval_wall_order hbox (hsort i ⟨j - 1, by omega⟩ hlt_ij)).2
      cases hσ : σB (arrB.edges[eR]'hlt).face i with
      | false =>
        exfalso; rw [hσ] at hci
        simp only [Bool.false_eq_true, ↓reduceIte] at hci; linarith
      | true => rfl
    · simp only [hij, decide_false]
      have hj' : j < m := by omega
      have hge_end : (getEdge arrB eR).pEnd.2 ≤ affEval Bstar[i] box.M := by
        rw [congrArg Prod.snd (hR_end j hj')]
        rcases eq_or_lt_of_le (show j ≤ i.1 by omega) with heq | hlt_ji
        · have hfi : i = ⟨j, hj'⟩ := Fin.ext heq.symm
          rw [hfi]; exact le_rfl
        · exact le_of_lt (eval_wall_order hbox (hsort ⟨j, hj'⟩ i hlt_ji)).2
      cases hσ : σB (arrB.edges[eR]'hlt).face i with
      | false => rfl
      | true =>
        exfalso; rw [hσ] at hci
        simp only [↓reduceIte] at hci; linarith

/-! ### Section 3: Splitting vs. Stabbing Lines and Coordinate-Free Stabbing Identity -/

/-- Predicate deciding whether a red dual line `r` is a splitting line for antipodal pair `j < m`
of slope-sorted `B*`: `r.1 < B*[0].1 ∨ B*[m-1].1 < r.1` for `j = 0`, and
`B*[j-1].1 < r.1 < B*[j].1` for `0 < j < m`. -/
@[expose]
noncomputable def isSplitLine (Bstar : List (ℝ × ℝ)) (j : ℕ) (r : ℝ × ℝ) : Bool :=
  if j = 0 then
    decProp (r.1 < (Bstar.getD 0 (0, 0)).1 ∨ (Bstar.getD (Bstar.length - 1) (0, 0)).1 < r.1)
  else
    decProp ((Bstar.getD (j - 1) (0, 0)).1 < r.1 ∧ r.1 < (Bstar.getD j (0, 0)).1)

/-- Evaluation of `isSplitLine` for `j = 0`. -/
theorem isSplitLine_zero (Bstar : List (ℝ × ℝ)) (r : ℝ × ℝ) :
    isSplitLine Bstar 0 r =
      decProp (r.1 < (Bstar.getD 0 (0, 0)).1 ∨
        (Bstar.getD (Bstar.length - 1) (0, 0)).1 < r.1) := by
  simp [isSplitLine]

/-- Evaluation of `isSplitLine` for `j ≠ 0`. -/
theorem isSplitLine_of_ne_zero (Bstar : List (ℝ × ℝ)) {j : ℕ} (hj : j ≠ 0) (r : ℝ × ℝ) :
    isSplitLine Bstar j r =
      decProp ((Bstar.getD (j - 1) (0, 0)).1 < r.1 ∧ r.1 < (Bstar.getD j (0, 0)).1) := by
  simp [isSplitLine, hj]

/-- Coordinate-free orientation sign `±1` for stabbing lines of antipodal pair `j < m` so that
`(stabOrient * lineSign r p < 0) ∧ (0 < stabOrient * lineSign r q)` is impossible for
`p ∈ F_j^-`, `q ∈ F_j^+`. -/
@[expose]
noncomputable def stabOrient (Bstar : List (ℝ × ℝ)) (j : ℕ) (r : ℝ × ℝ) : ℝ :=
  if j = 0 then 1
  else if decProp (r.1 < (Bstar.getD (j - 1) (0, 0)).1) then -1 else 1

/-- Orientation sign `stabOrient` for `j = 0`. -/
theorem stabOrient_zero (Bstar : List (ℝ × ℝ)) (r : ℝ × ℝ) :
    stabOrient Bstar 0 r = 1 := by
  simp [stabOrient]

/-- Orientation sign `stabOrient` for `j ≠ 0`. -/
theorem stabOrient_of_ne_zero (Bstar : List (ℝ × ℝ)) {j : ℕ} (hj : j ≠ 0) (r : ℝ × ℝ) :
    stabOrient Bstar j r =
      if decProp (r.1 < (Bstar.getD (j - 1) (0, 0)).1) then -1 else 1 := by
  simp [stabOrient, hj]

/-- Every red line `r` with slope distinct from all slopes in slope-sorted `B*` (`0 < B*.length`)
is a splitting line for a unique antipodal pair `j < B*.length`. -/
theorem isSplitLine_unique {Bstar : List (ℝ × ℝ)} (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    {r : ℝ × ℝ} (hne : ∀ i : Fin Bstar.length, r.1 ≠ Bstar[i].1) :
    ∃! j : Fin Bstar.length, isSplitLine Bstar j.1 r = true := by
  by_cases h0 : r.1 < Bstar[0].1 ∨ Bstar[Bstar.length - 1].1 < r.1
  · refine ⟨⟨0, hm⟩, ?_, ?_⟩
    · simp only [isSplitLine, ↓reduceIte, decProp_eq_true, list_getD_eq Bstar 0 (0, 0) hm,
        list_getD_eq Bstar (Bstar.length - 1) (0, 0) (by omega)]
      exact h0
    · intro j hj
      apply Fin.ext
      by_contra hjpos
      simp only [isSplitLine, hjpos, ↓reduceIte, decProp_eq_true,
        list_getD_eq Bstar (j.1 - 1) (0, 0) (by omega), list_getD_eq Bstar j.1 (0, 0) j.2] at hj
      rcases h0 with hlt0 | hgtM
      · have hle : Bstar[0].1 ≤ (Bstar[j.1 - 1]'(by omega)).1 := by
          rcases eq_or_lt_of_le (Nat.zero_le (j.1 - 1)) with heq | hlt
          · simp [← heq]
          · exact le_of_lt (hsort ⟨0, hm⟩ ⟨j.1 - 1, by omega⟩ hlt)
        linarith
      · have hle : Bstar[j.1].1 ≤ Bstar[Bstar.length - 1].1 := by
          rcases eq_or_lt_of_le (show j.1 ≤ Bstar.length - 1 by omega) with heq | hlt
          · simp [heq]
          · exact le_of_lt (hsort j ⟨Bstar.length - 1, by omega⟩ hlt)
        linarith
  · push Not at h0
    have hex : ∃ k, ∃ hk : k < Bstar.length, r.1 < Bstar[k].1 :=
      ⟨Bstar.length - 1, by omega, lt_of_le_of_ne h0.2 (hne ⟨Bstar.length - 1, by omega⟩)⟩
    classical
    let j := Nat.find hex
    obtain ⟨hj_lt, hj_gt⟩ := Nat.find_spec hex
    have hj_pos : 0 < j := by
      by_contra h0j
      have hjeq : j = 0 := by omega
      have hgt0 : r.1 < Bstar[0].1 := by convert hj_gt; exact hjeq.symm
      linarith [h0.1]
    have hj_prev : (Bstar[j - 1]'(by omega)).1 < r.1 := by
      have hmin := Nat.find_min hex (by omega : j - 1 < j)
      push Not at hmin
      exact lt_of_le_of_ne (hmin (by omega)) (hne ⟨j - 1, by omega⟩).symm
    refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
    · simp only [isSplitLine, show j ≠ 0 by omega, ↓reduceIte, decProp_eq_true,
        list_getD_eq Bstar (j - 1) (0, 0) (by omega), list_getD_eq Bstar j (0, 0) hj_lt]
      exact ⟨hj_prev, hj_gt⟩
    · intro k hk
      apply Fin.ext
      by_cases hk0 : k.1 = 0
      · simp only [isSplitLine, hk0, ↓reduceIte, decProp_eq_true, list_getD_eq Bstar 0 (0, 0) hm,
          list_getD_eq Bstar (Bstar.length - 1) (0, 0) (by omega)] at hk
        rcases hk with h | h <;> linarith [h0.1, h0.2]
      · simp only [isSplitLine, hk0, ↓reduceIte, decProp_eq_true,
          list_getD_eq Bstar (k.1 - 1) (0, 0) (by omega), list_getD_eq Bstar k.1 (0, 0) k.2] at hk
        by_contra hne_kj
        have hne_val : k.1 ≠ j := fun h ↦ hne_kj h
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have hle : Bstar[k.1].1 ≤ (Bstar[j - 1]'(by omega)).1 := by
            rcases eq_or_lt_of_le (show k.1 ≤ j - 1 by omega) with heq | hlt2
            · simp [heq]
            · exact le_of_lt (hsort k ⟨j - 1, by omega⟩ hlt2)
          linarith
        · have hle : (Bstar[j]'hj_lt).1 ≤ (Bstar[k.1 - 1]'(by omega)).1 := by
            rcases eq_or_lt_of_le (show j ≤ k.1 - 1 by omega) with heq | hlt2
            · simp [heq]
            · exact le_of_lt (hsort ⟨j, hj_lt⟩ ⟨k.1 - 1, by omega⟩ hlt2)
          linarith

/-- Sum of splitting-line counts over all `m` antipodal pairs equals `|R*|`, and sum of squares is
at most `|R*|²`. -/
theorem sum_splitCount_sq_le {Bstar Rstar : List (ℝ × ℝ)} (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    (hne : ∀ r ∈ Rstar, ∀ i : Fin Bstar.length, r.1 ≠ Bstar[i].1) :
    let s : ℕ → ℕ := fun j ↦ (Rstar.filter (isSplitLine Bstar j)).length
    ((List.range Bstar.length).map s).sum = Rstar.length ∧
    ((List.range Bstar.length).map (fun j ↦ s j * s j)).sum ≤ Rstar.length * Rstar.length := by
  dsimp only
  have hsum :
      ((List.range Bstar.length).map (fun j ↦ (Rstar.filter (isSplitLine Bstar j)).length)).sum =
      Rstar.length := by
    induction Rstar with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      have : ∀ n, ((List.range n).map (fun _ ↦ (0 : ℕ))).sum = 0 := fun n ↦ by
        induction n with | zero => rfl | succ n _ => simp [List.range_succ]
      exact this Bstar.length
    | cons r rest ih =>
      have hne_r := hne r (by simp)
      have hih := ih (fun r' hr' ↦ hne r' (List.mem_cons_of_mem _ hr'))
      obtain ⟨j₀, hj₀, huniq⟩ := isSplitLine_unique hm hsort hne_r
      have hmap_add : (List.range Bstar.length).map
            (fun j ↦ ((r :: rest).filter (isSplitLine Bstar j)).length) =
          (List.range Bstar.length).map (fun j ↦
            (if j = j₀.1 then 1 else 0) + (rest.filter (isSplitLine Bstar j)).length) := by
        apply List.map_congr_left
        intro j hj
        have hjlt : j < Bstar.length := List.mem_range.mp hj
        simp only [List.filter_cons]
        by_cases heq : j = j₀.1
        · subst heq; simp [hj₀]; omega
        · have hf : isSplitLine Bstar j r = false := by
            by_contra ht
            have ht' : isSplitLine Bstar j r = true := Bool.eq_true_of_not_eq_false ht
            exact heq (congrArg Fin.val (huniq ⟨j, hjlt⟩ ht'))
          simp [heq, hf]
      have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (l.map (fun x ↦ f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons a t ih2 => simp [ih2]; omega
      have hind_one :
          ((List.range Bstar.length).map (fun j ↦ if j = j₀.1 then (1 : ℕ) else 0)).sum = 1 := by
        have hsplit : List.range Bstar.length =
            List.range j₀.1 ++
              j₀.1 :: (List.range (Bstar.length - j₀.1 - 1)).map (· + (j₀.1 + 1)) := by
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 _
            simp only [List.getElem_range]
            by_cases h1 : k < j₀.1
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              by_cases h2 : k = j₀.1
              · simp [h2]
              · have hsub : k - (List.range j₀.1).length = (k - j₀.1 - 1) + 1 := by simp; omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
                omega
        rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        have hz1 : ((List.range j₀.1).map (fun j ↦ if j = j₀.1 then (1 : ℕ) else 0)).sum = 0 := by
          have : (List.range j₀.1).map (fun j ↦ if j = j₀.1 then (1 : ℕ) else 0) =
              List.replicate j₀.1 0 := by
            apply List.ext_getElem
            · simp
            · intro i hi _; simp only [List.getElem_map, List.getElem_range,
                List.getElem_replicate, ite_eq_right_iff, one_ne_zero, imp_false]
              simp only [List.length_map, List.length_range] at hi; omega
          rw [this]; simp
        have hz2 : (((List.range (Bstar.length - j₀.1 - 1)).map (· + (j₀.1 + 1))).map
            (fun j ↦ if j = j₀.1 then (1 : ℕ) else 0)).sum = 0 := by
          have : ((List.range (Bstar.length - j₀.1 - 1)).map (· + (j₀.1 + 1))).map
              (fun j ↦ if j = j₀.1 then (1 : ℕ) else 0) =
              List.replicate (Bstar.length - j₀.1 - 1) 0 := by
            apply List.ext_getElem
            · simp
            · intro i hi _; simp only [List.getElem_map, List.getElem_range,
                List.getElem_replicate, ite_eq_right_iff, one_ne_zero, imp_false]
              omega
          rw [this]; simp
        rw [hz1, hz2]; simp
      rw [hmap_add, hsum_add, hind_one, hih]
      simp [Nat.add_comm]
  refine ⟨hsum, ?_⟩
  have hsq : ∀ l : List ℕ, (l.map (fun x ↦ x * x)).sum ≤ l.sum * l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hexp : (a + rest.sum) * (a + rest.sum) =
          a * a + 2 * a * rest.sum + rest.sum * rest.sum := by ring
      omega
  have h := hsq ((List.range Bstar.length).map
    (fun j ↦ (Rstar.filter (isSplitLine Bstar j)).length))
  rw [List.map_map, hsum] at h
  exact h

/-- **Coordinate-Free Stabbing Property**: for any stabbing line `r` of antipodal pair `j < m`,
no `p ∈ InClosedCell B* (sigmaLeft m j)` and `q ∈ InClosedCell B* (sigmaRight m j)` can have
`stabOrient B* j r * lineSign r p < 0` and `0 < stabOrient B* j r * lineSign r q`. -/
theorem stabLine_not_neg_pos {Bstar : List (ℝ × ℝ)} (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    {j : ℕ} (hj : j < Bstar.length) {r : ℝ × ℝ}
    (hne : ∀ i : Fin Bstar.length, r.1 ≠ Bstar[i].1)
    (hstab : isSplitLine Bstar j r = false)
    {p q : ℝ × ℝ} (hp : InClosedCell Bstar (sigmaLeft Bstar.length j) p)
    (hq : InClosedCell Bstar (sigmaRight Bstar.length j) q) :
    ¬ (stabOrient Bstar j r * lineSign r p < 0 ∧ 0 < stabOrient Bstar j r * lineSign r q) := by
  rintro ⟨h1, h2⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [isSplitLine, ↓reduceIte, decProp_eq_false, list_getD_eq Bstar 0 (0, 0) hm,
      list_getD_eq Bstar (Bstar.length - 1) (0, 0) (by omega), not_or, not_lt] at hstab
    simp only [stabOrient, ↓reduceIte, one_mul] at h1 h2
    have hr0 : Bstar[0].1 < r.1 := lt_of_le_of_ne hstab.1 (hne ⟨0, hm⟩).symm
    have hrm : r.1 < Bstar[Bstar.length - 1].1 :=
      lt_of_le_of_ne hstab.2 (hne ⟨Bstar.length - 1, by omega⟩)
    have hp0 := hp ⟨0, hm⟩; have hq0 := hq ⟨0, hm⟩
    have hpm := hp ⟨Bstar.length - 1, by omega⟩; have hqm := hq ⟨Bstar.length - 1, by omega⟩
    simp only [sigmaLeft, sigmaRight, Nat.zero_le, Nat.not_lt_zero, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin, affEval_eq_mul_add] at hp0 hq0 hpm hqm
    simp only [lineSign_eq_sub, affEval_eq_mul_add] at h1 h2
    rcases le_total p.1 q.1 with hpq | hqp <;> nlinarith
  · simp only [isSplitLine, hj0, ↓reduceIte, decProp_eq_false,
      list_getD_eq Bstar (j - 1) (0, 0) (by omega),
      list_getD_eq Bstar j (0, 0) hj, not_and_or, not_lt] at hstab
    have hp_prev := hp ⟨j - 1, by omega⟩
    have hp_j := hp ⟨j, hj⟩
    have hq_prev := hq ⟨j - 1, by omega⟩
    have hq_j := hq ⟨j, hj⟩
    simp only [sigmaLeft, sigmaRight, show ¬ j ≤ j - 1 by omega, le_rfl,
      show j - 1 < j by omega, lt_irrefl, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, Fin.getElem_fin, affEval_eq_mul_add] at hp_prev hp_j hq_prev hq_j
    have hslope_j : Bstar[j - 1].1 < Bstar[j].1 := hsort ⟨j - 1, by omega⟩ ⟨j, hj⟩ (by dsimp; omega)
    have hpq : p.1 ≤ q.1 := by nlinarith
    simp only [lineSign_eq_sub, affEval_eq_mul_add] at h1 h2
    rcases hstab with hle_prev | hge_j
    · have hr_lt : r.1 < Bstar[j - 1].1 := lt_of_le_of_ne hle_prev (hne ⟨j - 1, by omega⟩)
      have hd : decProp (r.1 < (Bstar[j - 1]'(by omega)).1) = true := (decProp_eq_true _).mpr hr_lt
      simp only [stabOrient, hj0, ↓reduceIte, list_getD_eq Bstar (j - 1) (0, 0) (by omega),
        hd] at h1 h2
      nlinarith
    · have hr_gt : Bstar[j].1 < r.1 := lt_of_le_of_ne hge_j (hne ⟨j, hj⟩).symm
      have hnot_lt : ¬ r.1 < Bstar[j - 1].1 := by linarith
      have hd : decProp (r.1 < (Bstar[j - 1]'(by omega)).1) = false :=
        (decProp_eq_false _).mpr hnot_lt
      simp only [stabOrient, hj0, ↓reduceIte, list_getD_eq Bstar (j - 1) (0, 0) (by omega),
        hd, Bool.false_eq_true, one_mul] at h1 h2
      nlinarith

/-- **Coordinate-Free Stabbing Identity (`main.tex:899`)**: for any `p ∈ F_j^-`, `q ∈ F_j^+`
avoiding all red lines `R*`,
`stabCrossCount + xCount + yCount = stabCount`. -/
theorem stab_identity {Bstar Rstar : List (ℝ × ℝ)} (hm : 0 < Bstar.length)
    (hsort : ∀ a b : Fin Bstar.length, a.1 < b.1 → Bstar[a].1 < Bstar[b].1)
    {j : ℕ} (hj : j < Bstar.length)
    (hne : ∀ r ∈ Rstar, ∀ i : Fin Bstar.length, r.1 ≠ Bstar[i].1)
    {p q : ℝ × ℝ} (hp : InClosedCell Bstar (sigmaLeft Bstar.length j) p)
    (hq : InClosedCell Bstar (sigmaRight Bstar.length j) q)
    (hp_nz : ∀ r ∈ Rstar, lineSign r p ≠ 0) (hq_nz : ∀ r ∈ Rstar, lineSign r q ≠ 0) :
    let stab := Rstar.filter (fun r ↦ !isSplitLine Bstar j r)
    (stab.filter (fun r ↦ decProp (lineSign r p * lineSign r q < 0))).length +
    (stab.filter (fun r ↦ decProp (stabOrient Bstar j r * lineSign r p < 0))).length +
    (stab.filter (fun r ↦ decProp (0 < stabOrient Bstar j r * lineSign r q))).length =
      stab.length := by
  dsimp only
  induction Rstar with
  | nil => simp
  | cons r rest ih =>
    have hih := ih (fun r' hr' ↦ hne r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' ↦ hp_nz r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' ↦ hq_nz r' (List.mem_cons_of_mem _ hr'))
    simp only [List.filter_cons]
    cases hs : isSplitLine Bstar j r with
    | true => simpa using hih
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.filter_cons, List.length_cons]
      have hforb := stabLine_not_neg_pos hm hsort hj (hne r (by simp)) hs hp hq
      have hor_ne : stabOrient Bstar j r = 1 ∨ stabOrient Bstar j r = -1 := by
        unfold stabOrient; split_ifs <;> simp
      have hp0 : stabOrient Bstar j r * lineSign r p ≠ 0 := by
        have hnz := hp_nz r (by simp)
        rcases hor_ne with h | h <;> rw [h] <;> simp [hnz]
      have hq0 : stabOrient Bstar j r * lineSign r q ≠ 0 := by
        have hnz := hq_nz r (by simp)
        rcases hor_ne with h | h <;> rw [h] <;> simp [hnz]
      have hprod_eq : (stabOrient Bstar j r * lineSign r p) *
          (stabOrient Bstar j r * lineSign r q) = lineSign r p * lineSign r q := by
        rcases hor_ne with h | h <;> rw [h] <;> ring
      rcases lt_or_gt_of_ne hp0 with hpn | hpp <;> rcases lt_or_gt_of_ne hq0 with hqn | hqp
      · have hnc : ¬ lineSign r p * lineSign r q < 0 := by
          rw [← hprod_eq]; exact not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hpn hqn))
        have hd1 : decProp (lineSign r p * lineSign r q < 0) = false :=
          (decProp_eq_false _).mpr hnc
        have hd2 : decProp (stabOrient Bstar j r * lineSign r p < 0) = true :=
          (decProp_eq_true _).mpr hpn
        have hd3 : decProp (0 < stabOrient Bstar j r * lineSign r q) = false :=
          (decProp_eq_false _).mpr (not_lt.mpr (le_of_lt hqn))
        simp only [hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · exact absurd ⟨hpn, hqp⟩ hforb
      · have hc : lineSign r p * lineSign r q < 0 := by
          rw [← hprod_eq]; exact mul_neg_of_pos_of_neg hpp hqn
        have hd1 : decProp (lineSign r p * lineSign r q < 0) = true :=
          (decProp_eq_true _).mpr hc
        have hd2 : decProp (stabOrient Bstar j r * lineSign r p < 0) = false :=
          (decProp_eq_false _).mpr (not_lt.mpr (le_of_lt hpp))
        have hd3 : decProp (0 < stabOrient Bstar j r * lineSign r q) = false :=
          (decProp_eq_false _).mpr (not_lt.mpr (le_of_lt hqn))
        simp only [hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have hnc : ¬ lineSign r p * lineSign r q < 0 := by
          rw [← hprod_eq]; exact not_lt.mpr (le_of_lt (mul_pos hpp hqp))
        have hd1 : decProp (lineSign r p * lineSign r q < 0) = false :=
          (decProp_eq_false _).mpr hnc
        have hd2 : decProp (stabOrient Bstar j r * lineSign r p < 0) = false :=
          (decProp_eq_false _).mpr (not_lt.mpr (le_of_lt hpp))
        have hd3 : decProp (0 < stabOrient Bstar j r * lineSign r q) = true :=
          (decProp_eq_true _).mpr hqp
        simp only [hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

end Papers.arxiv_2401_02897
