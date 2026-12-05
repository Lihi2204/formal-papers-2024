module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Stitching

/-!
# Inductive Step for Configuration Types $t_2(d + 1)$ and $t_3(d + 1)$

This module proves that under $\mathcal{A}(d' + 1)$ (`condA (d' + 1)`) for $d' \ge 3$, every
canonical configuration of type $t_2(d' + 2)$ (`IsTypeCanon 1 c`) or $t_3(d' + 2)$
(`IsTypeCanon 2 c`) is covered (`c.Covered`), under standard Lean axioms:

- `Papers.arxiv_2406_00401.covered_of_isTypeCanon_one`: covers all nine normalized penultimate
  row patterns $r_2, r_4, r_5, r_7, r_8, r_{10}, r_{11}, r_{13}, r_{14}$ for canonical type
  $t_2(d' + 2)$ using `stitch_case2` and `claim_auxiliary_coordinates_general` part `(ii)`,
  directly repairing `r_8`, `r_{11}`, and the `(v, a)` coordinate pairing in `r_{10}`.
- `Papers.arxiv_2406_00401.covered_of_isTypeCanon_two`: covers all nine normalized penultimate
  row patterns $r_3, r_4, r_5, r_9, r_{10}, r_{11}, r_{12}, r_{13}, r_{14}$ for canonical type
  $t_3(d' + 2)$ using `stitch_case3`, `lhp_of_condA`, and `claim_auxiliary_coordinates_general`
  parts `(i)` and `(ii)`, directly repairing `r_5`, `r_{11}`, and `r_{12}`.

## Source correspondence

- `main.tex`, Section 4.2 (`\label{sec: induction step}`,
  Proposition `\ref{lem d-1aufd}` and Lemma `\ref{d-1aufd}`):
  - Case 2 (`main.tex:595-614`, `743-781`): `covered_of_isTypeCanon_one`.
  - Case 3 (`main.tex:615-637`, `784-815`): `covered_of_isTypeCanon_two`.

## Formalization Notes

Direct three-layer restricted-type constructions replace the faulty reductions in
`main.tex:598-600` (Case 2 `r_8, r_{11}`), `main.tex:620-624` (Case 3 `r_5, r_{11}, r_{12}`), and
`main.tex:770` (Case 2 `r_{10}` using `(v, a)` rather than `(v, y)`).
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section LayerPhiHelpers

private lemma init_eq_layerVert {d' : ℕ} (u : Fin (d' + 2) → Fin 3) {s : Fin 3}
    (hs : u ⟨(d' + 1) - 1, by omega⟩ = s) :
    Fin.init u = layerVert (Fin.init (Fin.init u)) s := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.init, layerVert_last]
    have hidx : (Fin.last d').castSucc = (⟨(d' + 1) - 1, by omega⟩ : Fin (d' + 2)) :=
      Fin.ext (by simp)
    simpa [hidx] using hs
  · simp [Fin.init]

private lemma init_ne_of_ne_of_last_eq {d : ℕ} {u v : Fin (d + 1) → Fin 3}
    (hne : u ≠ v) (hlast : u (Fin.last d) = v (Fin.last d)) :
    Fin.init u ≠ Fin.init v := by
  intro heq
  apply hne
  funext j
  refine Fin.lastCases hlast (fun i ↦ ?_) j
  simpa [Fin.init] using congrFun heq i

private lemma init_init_ne_of_init_ne_of_eq {d' : ℕ} {u v : Fin (d' + 2) → Fin 3}
    (hne : Fin.init u ≠ Fin.init v)
    (hpen : u ⟨(d' + 1) - 1, by omega⟩ = v ⟨(d' + 1) - 1, by omega⟩) :
    Fin.init (Fin.init u) ≠ Fin.init (Fin.init v) := by
  intro heq
  apply hne
  rw [init_eq_layerVert u rfl, init_eq_layerVert v rfl, heq, hpen]

private lemma exists_castSucc_ne_of_ne {d' : ℕ} {u₀ v₀ : Fin d' → Fin 3} {su sv : Fin 3}
    (hne : u₀ ≠ v₀) :
    ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ layerVert u₀ su j ≠ layerVert v₀ sv j := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact ⟨j.castSucc, Fin.castSucc_ne_last j, by simpa using hj⟩

private lemma mem_three_not_iff {α : Type*} {a b x y : α} :
    a ∉ ({b, x, y} : Set α) ↔ a ≠ b ∧ a ≠ x ∧ a ≠ y := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

private lemma mem_four_not_iff {α : Type*} {v a b x y : α} :
    v ∉ ({a, b, x, y} : Set α) ↔ v ≠ a ∧ v ≠ b ∧ v ≠ x ∧ v ≠ y := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

private lemma isPhi0_layerVert {d' : ℕ} {cfg : Config (d' + 1)}
    {a₀ b₀ x₀ y₀ : Fin d' → Fin 3} {sa sb sx sy : Fin 3}
    (ha : cfg.a = layerVert a₀ sa) (hb : cfg.b = layerVert b₀ sb)
    (hx : cfg.x = layerVert x₀ sx) (hy : cfg.y = layerVert y₀ sy)
    (sw : Bool)
    (hlast : sa = (if sw then sy else sx) ∧ sa ≠ sb ∧
      sa ≠ (if sw then sx else sy) ∧ sb ≠ (if sw then sx else sy))
    (hab : a₀ ≠ b₀) (hax : a₀ ≠ if sw then y₀ else x₀) (hay : a₀ ≠ if sw then x₀ else y₀)
    (hagree : ∃ j : Fin d',
      b₀ j = a₀ j ∨ b₀ j = (if sw then y₀ else x₀) j ∨ b₀ j = (if sw then x₀ else y₀) j) :
    IsPhi 0 cfg := by
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', sw, ?_⟩
  dsimp only
  obtain ⟨j, hj⟩ := hagree
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast hax hay hj ⊢
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, j.castSucc, Fin.castSucc_ne_last j, ?_⟩
    · rw [ha, hx, layerVert_last, layerVert_last]; exact hlast.1
    · rw [ha, hb, layerVert_last, layerVert_last]; exact hlast.2.1
    · rw [ha, hy, layerVert_last, layerVert_last]; exact hlast.2.2.1
    · rw [hb, hy, layerVert_last, layerVert_last]; exact hlast.2.2.2
    · rw [ha, hb]; exact exists_castSucc_ne_of_ne hab
    · rw [ha, hx]; exact exists_castSucc_ne_of_ne hax
    · rw [ha, hy]; exact exists_castSucc_ne_of_ne hay
    · rw [ha, hb, hx, hy]; simpa using hj
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, j.castSucc, Fin.castSucc_ne_last j, ?_⟩
    · rw [ha, hy, layerVert_last, layerVert_last]; exact hlast.1
    · rw [ha, hb, layerVert_last, layerVert_last]; exact hlast.2.1
    · rw [ha, hx, layerVert_last, layerVert_last]; exact hlast.2.2.1
    · rw [hb, hx, layerVert_last, layerVert_last]; exact hlast.2.2.2
    · rw [ha, hb]; exact exists_castSucc_ne_of_ne hab
    · rw [ha, hy]; exact exists_castSucc_ne_of_ne hax
    · rw [ha, hx]; exact exists_castSucc_ne_of_ne hay
    · rw [ha, hb, hx, hy]; simpa using hj

private lemma isPhi3_layerVert {d' : ℕ} {cfg : Config (d' + 1)}
    {a₀ b₀ x₀ y₀ : Fin d' → Fin 3} {sa sb sx sy : Fin 3}
    (ha : cfg.a = layerVert a₀ sa) (hb : cfg.b = layerVert b₀ sb)
    (hx : cfg.x = layerVert x₀ sx) (hy : cfg.y = layerVert y₀ sy)
    (sw : Bool)
    (hlast : sb = (if sw then sy else sx) ∧ sb ≠ sa ∧
      sb ≠ (if sw then sx else sy) ∧ sa ≠ (if sw then sx else sy))
    (hba : b₀ ≠ a₀) (hbx : b₀ ≠ if sw then y₀ else x₀) (hby : b₀ ≠ if sw then x₀ else y₀)
    (hagree : ∃ j : Fin d',
      a₀ j = b₀ j ∨ a₀ j = (if sw then y₀ else x₀) j ∨ a₀ j = (if sw then x₀ else y₀) j) :
    IsPhi 3 cfg := by
  have h0 : IsPhi 0 cfg.swapAB :=
    isPhi0_layerVert ((Config.swapAB_a cfg).trans hb) ((Config.swapAB_b cfg).trans ha)
      ((Config.swapAB_x cfg).trans hx) ((Config.swapAB_y cfg).trans hy) sw hlast hba hbx hby hagree
  exact Config.swapAB_swapAB cfg ▸ (isPhi_swapAB_0_3 cfg.swapAB).mp h0

private lemma isPhi1_layerVert {d' : ℕ} {cfg : Config (d' + 1)}
    {a₀ b₀ x₀ y₀ : Fin d' → Fin 3} {sa sb sx sy : Fin 3}
    (ha : cfg.a = layerVert a₀ sa) (hb : cfg.b = layerVert b₀ sb)
    (hx : cfg.x = layerVert x₀ sx) (hy : cfg.y = layerVert y₀ sy)
    (hlast : sa = sb ∧ sa ≠ sx ∧ sa ≠ sy ∧ sx ≠ sy)
    (hpre : (a₀ ≠ b₀ ∧ a₀ ≠ x₀ ∧ a₀ ≠ y₀) ∨ (b₀ ≠ a₀ ∧ b₀ ≠ x₀ ∧ b₀ ≠ y₀))
    (hpairs : ∃ i₁ i₂ : Fin d', i₁ ≠ i₂ ∧
      ((a₀ i₁ = x₀ i₁ ∧ a₀ i₂ = x₀ i₂) ∨ (a₀ i₁ = y₀ i₁ ∧ a₀ i₂ = y₀ i₂) ∨
       (b₀ i₁ = x₀ i₁ ∧ b₀ i₂ = x₀ i₂) ∨ (b₀ i₁ = y₀ i₁ ∧ b₀ i₂ = y₀ i₂))) :
    IsPhi 1 cfg := by
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha, hb, layerVert_last, layerVert_last]; exact hlast.1
  · rw [ha, hx, layerVert_last, layerVert_last]; exact hlast.2.1
  · rw [ha, hy, layerVert_last, layerVert_last]; exact hlast.2.2.1
  · rw [hx, hy, layerVert_last, layerVert_last]; exact hlast.2.2.2
  · rcases hpre with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · rw [ha, hb]; exact exists_castSucc_ne_of_ne h1
      · rw [ha, hx]; exact exists_castSucc_ne_of_ne h2
      · rw [ha, hy]; exact exists_castSucc_ne_of_ne h3
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [hb, ha]; exact exists_castSucc_ne_of_ne h1
      · rw [hb, hx]; exact exists_castSucc_ne_of_ne h2
      · rw [hb, hy]; exact exists_castSucc_ne_of_ne h3
  · rcases hpairs with ⟨i₁, i₂, hi12, hp⟩
    refine ⟨i₁.castSucc, i₂.castSucc, Fin.castSucc_injective d' |>.ne hi12,
      Fin.castSucc_ne_last i₁, Fin.castSucc_ne_last i₂, ?_⟩
    rw [ha, hb, hx, hy]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
    · exact Or.inr (Or.inl ⟨by simpa using h1, by simpa using h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simpa using h1, by simpa using h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simpa using h1, by simpa using h2⟩))

private lemma isPhi2_layerVert {d' : ℕ} {cfg : Config (d' + 1)}
    {a₀ b₀ x₀ y₀ : Fin d' → Fin 3} {sa sb sx sy : Fin 3}
    (ha : cfg.a = layerVert a₀ sa) (hb : cfg.b = layerVert b₀ sb)
    (hx : cfg.x = layerVert x₀ sx) (hy : cfg.y = layerVert y₀ sy)
    (sw : Bool)
    (hlast : sa = (if sw then sy else sx) ∧ sb = (if sw then sx else sy) ∧ sa ≠ sb)
    (hagree : ∃ j : Fin d',
      a₀ j = (if sw then x₀ else y₀) j ∨ b₀ j = (if sw then y₀ else x₀) j) :
    IsPhi 2 cfg := by
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', sw, ?_⟩
  dsimp only
  obtain ⟨j, hj⟩ := hagree
  cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast hj ⊢
  · refine ⟨?_, ?_, ?_, j.castSucc, Fin.castSucc_ne_last j, ?_⟩
    · rw [ha, hx, layerVert_last, layerVert_last]; exact hlast.1
    · rw [hb, hy, layerVert_last, layerVert_last]; exact hlast.2.1
    · rw [ha, hb, layerVert_last, layerVert_last]; exact hlast.2.2
    · rw [ha, hb, hx, hy]; simpa using hj
  · refine ⟨?_, ?_, ?_, j.castSucc, Fin.castSucc_ne_last j, ?_⟩
    · rw [ha, hy, layerVert_last, layerVert_last]; exact hlast.1
    · rw [hb, hx, layerVert_last, layerVert_last]; exact hlast.2.1
    · rw [ha, hb, layerVert_last, layerVert_last]; exact hlast.2.2
    · rw [ha, hb, hx, hy]; simpa using hj

end LayerPhiHelpers

section CaseTwo

private lemma case2_cover_of_phis {d' : ℕ} (hA : condA (d' + 1)) (c' : Config (d' + 2))
    (hc' : IsTypeCanon 1 c') {r₀ r₁ r₂ r₃ : Fin 3}
    (hr_eq : c'.row ⟨(d' + 1) - 1, by omega⟩ = ![r₀, r₁, r₂, r₃])
    (v' w' : Fin d' → Fin 3) (hvw' : v' ≠ w')
    (hv' : v' ∉ ({Fin.init (Fin.init c'.a), Fin.init (Fin.init c'.b),
      Fin.init (Fin.init c'.x), Fin.init (Fin.init c'.y)} : Set (Fin d' → Fin 3)))
    (hw' : w' ∉ ({Fin.init (Fin.init c'.a), Fin.init (Fin.init c'.b),
      Fin.init (Fin.init c'.x), Fin.init (Fin.init c'.y)} : Set (Fin d' → Fin 3)))
    (sv sw : Fin 3)
    (hL0 : ∀ L₀ : Config (d' + 1),
      L₀.a = layerVert w' sw → L₀.b = layerVert (Fin.init (Fin.init c'.b)) r₁ →
      L₀.x = layerVert (Fin.init (Fin.init c'.a)) r₀ → L₀.y = layerVert v' sv →
      ∃ p, IsPhi p L₀)
    (hL1 : ∀ L₁ : Config (d' + 1),
      L₁.a = layerVert (Fin.init (Fin.init c'.a)) r₀ → L₁.b = layerVert v' sv →
      L₁.x = layerVert (Fin.init (Fin.init c'.x)) r₂ → L₁.y = layerVert w' sw →
      ∃ p, IsPhi p L₁)
    (hL2 : ∀ L₂ : Config (d' + 1),
      L₂.a = layerVert v' sv → L₂.b = layerVert w' sw →
      L₂.x = layerVert (Fin.init (Fin.init c'.y)) r₃ →
      L₂.y = layerVert (Fin.init (Fin.init c'.a)) r₀ → ∃ p, IsPhi p L₂) :
    c'.Covered := by
  rw [isTypeCanon_iff] at hc'
  rcases hc' with ⟨_, ha0, hb0, hx1, hy2, hpref⟩
  simp only [lastCoord_succ, initPrefix_succ] at ha0 hb0 hx1 hy2 hpref
  obtain ⟨hab', hax', hay'⟩ := mem_three_not_iff.mp hpref
  have ha_init : Fin.init c'.a = layerVert (Fin.init (Fin.init c'.a)) r₀ :=
    init_eq_layerVert c'.a (by rw [← Config.row_zero, hr_eq]; rfl)
  have hb_init : Fin.init c'.b = layerVert (Fin.init (Fin.init c'.b)) r₁ :=
    init_eq_layerVert c'.b (by rw [← Config.row_one, hr_eq]; rfl)
  have hx_init : Fin.init c'.x = layerVert (Fin.init (Fin.init c'.x)) r₂ :=
    init_eq_layerVert c'.x (by rw [← Config.row_two, hr_eq]; rfl)
  have hy_init : Fin.init c'.y = layerVert (Fin.init (Fin.init c'.y)) r₃ :=
    init_eq_layerVert c'.y (by rw [← Config.row_three, hr_eq]; rfl)
  let v := layerVert v' sv
  let w := layerVert w' sw
  have hdist := liftAuxPair_distinct_of_init (Fin.init c'.a) (Fin.init c'.b)
    (Fin.init c'.x) (Fin.init c'.y) v' w' hvw' hv' hw' sv sw
  dsimp only at hdist
  have hvw : v ≠ w := hdist.1
  obtain ⟨hva, hvb, hvx, hvy⟩ := mem_four_not_iff.mp hdist.2.1
  obtain ⟨hwa, hwb, hwx, hwy⟩ := mem_four_not_iff.mp hdist.2.2
  let L₀ : Config (d' + 1) :=
    { a := w, b := Fin.init c'.b, x := Fin.init c'.a, y := v
      a_ne_b := hwb, a_ne_x := hwa, a_ne_y := hvw.symm
      b_ne_x := hab'.symm, b_ne_y := hvb.symm, x_ne_y := hva.symm }
  let L₁ : Config (d' + 1) :=
    { a := Fin.init c'.a, b := v, x := Fin.init c'.x, y := w
      a_ne_b := hva.symm, a_ne_x := hax', a_ne_y := hwa.symm
      b_ne_x := hvx, b_ne_y := hvw, x_ne_y := hwx.symm }
  let L₂ : Config (d' + 1) :=
    { a := v, b := w, x := Fin.init c'.y, y := Fin.init c'.a
      a_ne_b := hvw, a_ne_x := hvy, a_ne_y := hva
      b_ne_x := hwy, b_ne_y := hwa, x_ne_y := hay'.symm }
  obtain ⟨p₀, hp₀⟩ := hL0 L₀ rfl hb_init ha_init rfl
  obtain ⟨p₁, hp₁⟩ := hL1 L₁ ha_init rfl hx_init rfl
  obtain ⟨p₂, hp₂⟩ := hL2 L₂ rfl rfl hy_init ha_init
  have hcov0 := covered_of_isPhi hA p₀ hp₀
  have hcov1 := covered_of_isPhi hA p₁ hp₁
  have hcov2 := covered_of_isPhi hA p₂ hp₂
  rw [covered_def] at hcov0 hcov1 hcov2
  obtain ⟨_, P₀, hP₀a, hP₀b, hP₀v⟩ := hcov0
  obtain ⟨_, P₁, hP₁a, hP₁b, hP₁v⟩ := hcov1
  obtain ⟨_, P₂, hP₂a, hP₂b, hP₂v⟩ := hcov2
  exact stitch_case2 c' ha0 hb0 hx1 hy2 hpref v w hvw hdist.2.1 hdist.2.2
    P₀ hP₀a hP₀b hP₀v P₁ hP₁a hP₁b hP₁v P₂ hP₂a hP₂b hP₂v

/-- Inductive step for configuration type `t₂(d' + 2)` (`IsTypeCanon 1`): under `condA (d' + 1)`
with `3 ≤ d'`, every canonical configuration of type `t₂(d' + 2)` is covered. All nine normalized
penultimate rows (`r_2, r_4, r_5, r_7, r_8, r_{10}, r_{11}, r_{13}, r_{14}`) are handled directly,
including repairs for `r_8`, `r_{11}`, and the `(v, a)` coordinate pairing in `r_{10}`. -/
theorem covered_of_isTypeCanon_one {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    {c : Config (d' + 2)} (hc : IsTypeCanon 1 c) : c.Covered := by
  have hc0 := hc
  rw [isTypeCanon_iff] at hc0
  rcases hc0 with ⟨_, _, _, _, _, hpref⟩
  simp only [initPrefix_succ] at hpref
  have hay_c := (mem_three_not_iff.mp hpref).2.2
  have hj_ex : ∃ j : Fin (d' + 1), c.a j.castSucc ≠ c.y j.castSucc := by
    by_contra hno
    push Not at hno
    exact hay_c (funext hno)
  obtain ⟨j, hj⟩ := hj_ex
  let c' := permutePenultAndNormalizeRow (Nat.succ_pos d') j c
  have hsym : SymEquiv c c' := symEquiv_permutePenultAndNormalizeRow (Nat.succ_pos d') j c
  refine (symEquiv_iff_covered hsym).mpr ?_
  have hc' : IsTypeCanon 1 c' :=
    (isTypeCanon_permutePenultAndNormalizeRow (Nat.succ_pos d') j c 1).mpr hc
  have hc'0 := hc'
  rw [isTypeCanon_iff] at hc'0
  rcases hc'0 with ⟨_, _, _, _, _, hpref'⟩
  simp only [initPrefix_succ] at hpref'
  obtain ⟨hab', hax', _⟩ := mem_three_not_iff.mp hpref'
  let r : Fin 4 → Fin 3 := c'.row ⟨(d' + 1) - 1, by omega⟩
  have hr_ft : firstTraversalRow r = r :=
    permutePenultAndNormalizeRow_penult_firstTraversal (Nat.succ_pos d') j c
  have hr03 : r 0 ≠ r 3 := by
    intro heq
    have h03 := (permutePenultAndNormalizeRow_penult_eq_iff (Nat.succ_pos d') j c 0 3).mp heq
    exact hj (by simpa using h03)
  let a' := Fin.init (Fin.init c'.a)
  let b' := Fin.init (Fin.init c'.b)
  let x' := Fin.init (Fin.init c'.x)
  let y' := Fin.init (Fin.init c'.y)
  obtain ⟨v', w', hvw', hv', hw', ⟨k, hka⟩, ⟨i₁, i₂, hi12, hi1, hi2⟩⟩ :=
    (claim_auxiliary_coordinates_general hd a' b' x' y').2
  obtain ⟨hva, hvb, _, hvy⟩ := mem_four_not_iff.mp hv'
  obtain ⟨hwa, hwb, _, hwy⟩ := mem_four_not_iff.mp hw'
  have hba_of_r01 : r 0 = r 1 → b' ≠ a' := fun hr01 ↦ by
    dsimp only [r] at hr01
    rw [Config.row_zero, Config.row_one] at hr01
    exact (init_init_ne_of_init_ne_of_eq hab' hr01).symm
  have hax_of_r02 : r 0 = r 2 → a' ≠ x' := fun hr02 ↦ by
    dsimp only [r] at hr02
    rw [Config.row_zero, Config.row_two] at hr02
    exact init_init_ne_of_init_ne_of_eq hax' hr02
  rcases row_fourteen_cases r hr_ft with
      hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exfalso; rw [hr] at hr03; exact hr03 (by decide)
  · have hba' : b' ≠ a' := hba_of_r01 (by rw [hr]; decide)
    have hax' : a' ≠ x' := hax_of_r02 (by rw [hr]; decide)
    refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 2 1 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hwb.symm hba' hvb.symm ⟨i₁, Or.inr (Or.inr hi1.symm)⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hva.symm hax' hwa.symm ⟨i₁, Or.inr (Or.inr hi1)⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hvw'.symm hwy hwa ⟨i₁, Or.inl hi1⟩⟩
  · exfalso; rw [hr] at hr03; exact hr03 (by decide)
  · have hba' : b' ≠ a' := hba_of_r01 (by rw [hr]; decide)
    refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 1 2 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hwb.symm hba' hvb.symm ⟨i₁, Or.inr (Or.inr hi1.symm)⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hva (mem_four_not_iff.mp hv').2.2.1 hvw' ⟨k, Or.inl hka.symm⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hvw' hvy hva ⟨i₁, Or.inl hi1.symm⟩⟩
  · have hba' : b' ≠ a' := hba_of_r01 (by rw [hr]; decide)
    refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 1 2 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hwb.symm hba' hvb.symm ⟨i₁, Or.inr (Or.inr hi1.symm)⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hva (mem_four_not_iff.mp hv').2.2.1 hvw' ⟨k, Or.inl hka.symm⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hvw'.symm hwy hwa ⟨i₁, Or.inl hi1⟩⟩
  · exfalso; rw [hr] at hr03; exact hr03 (by decide)
  · have hax' : a' ≠ x' := hax_of_r02 (by rw [hr]; decide)
    refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 2 1 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inl ⟨hwb, hwa, hvw'.symm⟩) ⟨i₁, i₂, hi12, Or.inr (Or.inl ⟨hi1.symm, hi2.symm⟩)⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hva.symm hax' hwa.symm ⟨i₁, Or.inr (Or.inr hi1)⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hvw'.symm hwy hwa ⟨i₁, Or.inl hi1⟩⟩
  · have hax' : a' ≠ x' := hax_of_r02 (by rw [hr]; decide)
    refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 2 1 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inl ⟨hwb, hwa, hvw'.symm⟩) ⟨i₁, i₂, hi12, Or.inr (Or.inl ⟨hi1.symm, hi2.symm⟩)⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hva.symm hax' hwa.symm ⟨i₁, Or.inr (Or.inr hi1)⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hvw' hvy hva ⟨i₁, Or.inl hi1.symm⟩⟩
  · exfalso; rw [hr] at hr03; exact hr03 (by decide)
  · refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 1 0 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy false (by decide) ⟨i₁, Or.inl hi1.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy true (by decide) ⟨i₁, Or.inr hi1⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy false (by decide) ⟨k, Or.inl hka⟩⟩
  · refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 1 0 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy false (by decide) ⟨i₁, Or.inl hi1.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy true (by decide) ⟨i₁, Or.inr hi1⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy true (by decide)
        hvw'.symm hwa hwy ⟨i₁, Or.inl hi1⟩⟩
  · exfalso; rw [hr] at hr03; exact hr03 (by decide)
  · refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 2 1 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inl ⟨hwb, hwa, hvw'.symm⟩) ⟨i₁, i₂, hi12, Or.inr (Or.inl ⟨hi1.symm, hi2.symm⟩)⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hva (mem_four_not_iff.mp hv').2.2.1 hvw' ⟨k, Or.inl hka.symm⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hvw'.symm hwy hwa ⟨i₁, Or.inl hi1⟩⟩
  · refine case2_cover_of_phis hA c' hc' hr v' w' hvw' hv' hw' 2 1 ?_ ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inl ⟨hwb, hwa, hvw'.symm⟩) ⟨i₁, i₂, hi12, Or.inr (Or.inl ⟨hi1.symm, hi2.symm⟩)⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hva (mem_four_not_iff.mp hv').2.2.1 hvw' ⟨k, Or.inl hka.symm⟩⟩
    · intro L₂ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hvw' hvy hva ⟨i₁, Or.inl hi1.symm⟩⟩

end CaseTwo

section CaseThree

private lemma case3_cover_of_phis {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    (c' : Config (d' + 2)) (hc' : IsTypeCanon 2 c') {r₀ r₁ r₂ r₃ : Fin 3}
    (hr_eq : c'.row ⟨(d' + 1) - 1, by omega⟩ = ![r₀, r₁, r₂, r₃])
    (v' w' : Fin d' → Fin 3) (hvw' : v' ≠ w')
    (hv' : v' ∉ ({Fin.init (Fin.init c'.a), Fin.init (Fin.init c'.b),
      Fin.init (Fin.init c'.x), Fin.init (Fin.init c'.y)} : Set (Fin d' → Fin 3)))
    (hw' : w' ∉ ({Fin.init (Fin.init c'.a), Fin.init (Fin.init c'.b),
      Fin.init (Fin.init c'.x), Fin.init (Fin.init c'.y)} : Set (Fin d' → Fin 3)))
    (sv sw : Fin 3)
    (hL0 : ∀ L₀ : Config (d' + 1),
      L₀.a = layerVert (Fin.init (Fin.init c'.a)) r₀ → L₀.b = layerVert v' sv →
      L₀.x = layerVert w' sw → L₀.y = layerVert (Fin.init (Fin.init c'.x)) r₂ →
      ∃ p, IsPhi p L₀)
    (hL1 : ∀ L₁ : Config (d' + 1),
      L₁.a = layerVert w' sw → L₁.b = layerVert (Fin.init (Fin.init c'.b)) r₁ →
      L₁.x = layerVert v' sv → L₁.y = layerVert (Fin.init (Fin.init c'.y)) r₃ →
      ∃ p, IsPhi p L₁) :
    c'.Covered := by
  rw [isTypeCanon_iff] at hc'
  rcases hc' with ⟨_, ha0, hx0, hb1, hy1⟩
  simp only [lastCoord_succ] at ha0 hx0 hb1 hy1
  have hnax : Fin.init c'.a ≠ Fin.init c'.x :=
    init_ne_of_ne_of_last_eq c'.a_ne_x (ha0.trans hx0.symm)
  have hnby : Fin.init c'.b ≠ Fin.init c'.y :=
    init_ne_of_ne_of_last_eq c'.b_ne_y (hb1.trans hy1.symm)
  have ha_init : Fin.init c'.a = layerVert (Fin.init (Fin.init c'.a)) r₀ :=
    init_eq_layerVert c'.a (by rw [← Config.row_zero, hr_eq]; rfl)
  have hb_init : Fin.init c'.b = layerVert (Fin.init (Fin.init c'.b)) r₁ :=
    init_eq_layerVert c'.b (by rw [← Config.row_one, hr_eq]; rfl)
  have hx_init : Fin.init c'.x = layerVert (Fin.init (Fin.init c'.x)) r₂ :=
    init_eq_layerVert c'.x (by rw [← Config.row_two, hr_eq]; rfl)
  have hy_init : Fin.init c'.y = layerVert (Fin.init (Fin.init c'.y)) r₃ :=
    init_eq_layerVert c'.y (by rw [← Config.row_three, hr_eq]; rfl)
  let v := layerVert v' sv
  let w := layerVert w' sw
  have hdist := liftAuxPair_distinct_of_init (Fin.init c'.a) (Fin.init c'.b)
    (Fin.init c'.x) (Fin.init c'.y) v' w' hvw' hv' hw' sv sw
  dsimp only at hdist
  have hvw : v ≠ w := hdist.1
  obtain ⟨hva, hvb, hvx, hvy⟩ := mem_four_not_iff.mp hdist.2.1
  obtain ⟨hwa, hwb, hwx, hwy⟩ := mem_four_not_iff.mp hdist.2.2
  let L₀ : Config (d' + 1) :=
    { a := Fin.init c'.a, b := v, x := w, y := Fin.init c'.x
      a_ne_b := hva.symm, a_ne_x := hwa.symm, a_ne_y := hnax
      b_ne_x := hvw, b_ne_y := hvx, x_ne_y := hwx }
  let L₁ : Config (d' + 1) :=
    { a := w, b := Fin.init c'.b, x := v, y := Fin.init c'.y
      a_ne_b := hwb, a_ne_x := hvw.symm, a_ne_y := hwy
      b_ne_x := hvb.symm, b_ne_y := hnby, x_ne_y := hvy }
  obtain ⟨p₀, hp₀⟩ := hL0 L₀ ha_init rfl rfl hx_init
  obtain ⟨p₁, hp₁⟩ := hL1 L₁ rfl hb_init rfl hy_init
  have hcov0 := covered_of_isPhi hA p₀ hp₀
  have hcov1 := covered_of_isPhi hA p₁ hp₁
  rw [covered_def] at hcov0 hcov1
  obtain ⟨_, P₀, hP₀a, hP₀b, hP₀v⟩ := hcov0
  obtain ⟨_, P₁, hP₁a, hP₁b, hP₁v⟩ := hcov1
  obtain ⟨_, P₂, hP₂a, hP₂b, hP₂v⟩ := lhp_of_condA (by omega : 4 ≤ d' + 1) hA hvw
  exact stitch_case3 c' ha0 hb1 hx0 hy1 v w hvw hdist.2.1 hdist.2.2
    P₀ hP₀a hP₀b hP₀v P₁ hP₁a hP₁b hP₁v P₂ hP₂a hP₂b hP₂v

/-- Inductive step for configuration type `t₃(d' + 2)` (`IsTypeCanon 2`): under `condA (d' + 1)`
with `3 ≤ d'`, every canonical configuration of type `t₃(d' + 2)` is covered. All nine normalized
penultimate rows (`r_3, r_4, r_5, r_9, r_{10}, r_{11}, r_{12}, r_{13}, r_{14}`) are handled
directly, using `lhp_of_condA` for `L₂`, `claim_auxiliary_coordinates_general` part `(i)` for
`r_3, r_4, r_9, r_{10}`, and part `(ii)` for `r_5, r_{11}, r_{12}, r_{13}, r_{14}` (including
direct repairs for `r_5, r_{11}, r_{12}`). -/
theorem covered_of_isTypeCanon_two {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    {c : Config (d' + 2)} (hc : IsTypeCanon 2 c) : c.Covered := by
  have hc0 := hc
  rw [isTypeCanon_iff] at hc0
  rcases hc0 with ⟨_, ha0, hx0, _, _⟩
  simp only [lastCoord_succ] at ha0 hx0
  have hnax_c : Fin.init c.a ≠ Fin.init c.x :=
    init_ne_of_ne_of_last_eq c.a_ne_x (ha0.trans hx0.symm)
  have hj_ex : ∃ j : Fin (d' + 1), c.a j.castSucc ≠ c.x j.castSucc := by
    by_contra hno
    push Not at hno
    exact hnax_c (funext hno)
  obtain ⟨j, hj⟩ := hj_ex
  let c' := permutePenultAndNormalizeRow (Nat.succ_pos d') j c
  have hsym : SymEquiv c c' := symEquiv_permutePenultAndNormalizeRow (Nat.succ_pos d') j c
  refine (symEquiv_iff_covered hsym).mpr ?_
  have hc' : IsTypeCanon 2 c' :=
    (isTypeCanon_permutePenultAndNormalizeRow (Nat.succ_pos d') j c 2).mpr hc
  have hc'0 := hc'
  rw [isTypeCanon_iff] at hc'0
  rcases hc'0 with ⟨_, _, _, hb1', hy1'⟩
  simp only [lastCoord_succ] at hb1' hy1'
  have hnby' : Fin.init c'.b ≠ Fin.init c'.y :=
    init_ne_of_ne_of_last_eq c'.b_ne_y (hb1'.trans hy1'.symm)
  let r : Fin 4 → Fin 3 := c'.row ⟨(d' + 1) - 1, by omega⟩
  have hr_ft : firstTraversalRow r = r :=
    permutePenultAndNormalizeRow_penult_firstTraversal (Nat.succ_pos d') j c
  have hr02 : r 0 ≠ r 2 := by
    intro heq
    have h02 := (permutePenultAndNormalizeRow_penult_eq_iff (Nat.succ_pos d') j c 0 2).mp heq
    exact hj (by simpa using h02)
  let a' := Fin.init (Fin.init c'.a)
  let b' := Fin.init (Fin.init c'.b)
  let x' := Fin.init (Fin.init c'.x)
  let y' := Fin.init (Fin.init c'.y)
  obtain ⟨v1', w1', hvw1', hv1', hw1', ⟨k₁, hk1a⟩, ⟨k₂, hk2b⟩⟩ :=
    (claim_auxiliary_coordinates_general hd a' b' x' y').1
  obtain ⟨hv1a, _, hv1x, _⟩ := mem_four_not_iff.mp hv1'
  obtain ⟨_, hw1b, _, hw1y⟩ := mem_four_not_iff.mp hw1'
  obtain ⟨v2', w2', hvw2', hv2', hw2', ⟨k, hka⟩, ⟨i₁, i₂, hi12, hi1, hi2⟩⟩ :=
    (claim_auxiliary_coordinates_general hd a' b' x' y').2
  obtain ⟨hv2a, hv2b, hv2x, _⟩ := mem_four_not_iff.mp hv2'
  obtain ⟨_, hw2b, _, hw2y⟩ := mem_four_not_iff.mp hw2'
  have hby_of_r13 : r 1 = r 3 → b' ≠ y' := fun hr13 ↦ by
    dsimp only [r] at hr13
    rw [Config.row_one, Config.row_three] at hr13
    exact init_init_ne_of_init_ne_of_eq hnby' hr13
  rcases row_fourteen_cases r hr_ft with
      hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exfalso; rw [hr] at hr02; exact hr02 (by decide)
  · exfalso; rw [hr] at hr02; exact hr02 (by decide)
  · refine case3_cover_of_phis hd hA c' hc' hr v1' w1' hvw1' hv1' hw1' 2 2 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hv1a hvw1' hv1x ⟨k₁, Or.inl hk1a.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy false (by decide) ⟨k₂, Or.inr hk2b.symm⟩⟩
  · refine case3_cover_of_phis hd hA c' hc' hr v1' w1' hvw1' hv1' hw1' 2 2 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hv1a hvw1' hv1x ⟨k₁, Or.inl hk1a.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hw1b hvw1'.symm hw1y ⟨k₂, Or.inr (Or.inl hk2b.symm)⟩⟩
  · refine case3_cover_of_phis hd hA c' hc' hr v2' w2' hvw2' hv2' hw2' 1 0 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy false (by decide) ⟨i₁, Or.inr hi1⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inl ⟨hw2b, hvw2'.symm, hw2y⟩) ⟨i₁, i₂, hi12, Or.inl ⟨hi1.symm, hi2.symm⟩⟩⟩
  · exfalso; rw [hr] at hr02; exact hr02 (by decide)
  · exfalso; rw [hr] at hr02; exact hr02 (by decide)
  · exfalso; rw [hr] at hr02; exact hr02 (by decide)
  · refine case3_cover_of_phis hd hA c' hc' hr v1' w1' hvw1' hv1' hw1' 2 2 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hv1a hvw1' hv1x ⟨k₁, Or.inl hk1a.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨0, isPhi0_layerVert ha hb hx hy false (by decide)
        hw1b hvw1'.symm hw1y ⟨k₂, Or.inr (Or.inl hk2b.symm)⟩⟩
  · refine case3_cover_of_phis hd hA c' hc' hr v1' w1' hvw1' hv1' hw1' 2 2 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy false (by decide)
        hv1a hvw1' hv1x ⟨k₁, Or.inl hk1a.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy false (by decide) ⟨k₂, Or.inr hk2b.symm⟩⟩
  · refine case3_cover_of_phis hd hA c' hc' hr v2' w2' hvw2' hv2' hw2' 1 2 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy true (by decide)
        hv2a hv2x hvw2' ⟨k, Or.inl hka.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy true (by decide) ⟨i₁, Or.inl hi1.symm⟩⟩
  · refine case3_cover_of_phis hd hA c' hc' hr v2' w2' hvw2' hv2' hw2' 2 1 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy true (by decide)
        hv2a hv2x hvw2' ⟨k, Or.inl hka.symm⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inl ⟨hw2b, hvw2'.symm, hw2y⟩) ⟨i₁, i₂, hi12, Or.inl ⟨hi1.symm, hi2.symm⟩⟩⟩
  · have hby' : b' ≠ y' := hby_of_r13 (by rw [hr]; decide)
    refine case3_cover_of_phis hd hA c' hc' hr v2' w2' hvw2' hv2' hw2' 2 0 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨2, isPhi2_layerVert ha hb hx hy false (by decide) ⟨i₁, Or.inr hi1⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨3, isPhi3_layerVert ha hb hx hy true (by decide)
        hw2b.symm hby' hv2b.symm ⟨i₁, Or.inr (Or.inr hi1.symm)⟩⟩
  · refine case3_cover_of_phis hd hA c' hc' hr v2' w2' hvw2' hv2' hw2' 0 1 ?_ ?_
    · intro L₀ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inr ⟨hv2a, hvw2', hv2x⟩) ⟨i₁, i₂, hi12, Or.inr (Or.inr (Or.inl ⟨hi1, hi2⟩))⟩⟩
    · intro L₁ ha hb hx hy
      exact ⟨1, isPhi1_layerVert ha hb hx hy (by decide)
        (Or.inl ⟨hw2b, hvw2'.symm, hw2y⟩) ⟨i₁, i₂, hi12, Or.inl ⟨hi1.symm, hi2.symm⟩⟩⟩

end CaseThree

end Papers.arxiv_2406_00401
