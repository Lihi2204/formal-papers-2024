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
# Inductive Step Case 1: Type $t_1(d + 1)$ Configurations

This module formalizes Case 1 of the inductive step (`Proposition \ref{lem d-1aufd}` and
`Lemma \ref{d-1aufd}`) from Section 4 of *Loose Hamilton paths in the 3-uniform cube hypergraph*
(`arXiv:2406.00401`) under standard Lean axioms:

- `Papers.arxiv_2406_00401.covered_of_isTypeCanon_zero_of_penult`: for every $d' \ge 3$ and
  assuming $\mathcal{A}(d' + 1)$, every canonical configuration of type $t_1(d' + 2)$ whose
  penultimate row is first-traversal normalized and separates $a$ from $x$ belongs to one of the
  nine valid patterns $r_3, r_4, r_5, r_9, r_{10}, r_{11}, r_{12}, r_{13}, r_{14}$ and is covered.
- `Papers.arxiv_2406_00401.covered_of_isTypeCanon_zero`: general Case 1 inductive implication
  showing that for $d' \ge 3$ and assuming $\mathcal{A}(d' + 1)$, every configuration with
  `IsTypeCanon 0 c` is covered, by permuting a separating coordinate into the penultimate
  position via `permutePenultAndNormalizeRow`.

## Source correspondence

- `main.tex`, Section 4:
  - Case 1 setup and valid penultimate rows (`main.tex:560-593`, `Figure \ref{fig_t1}`,
    `Pictures/InductionConfigs1.pdf`): `covered_of_isTypeCanon_zero_of_penult`,
    `covered_of_isTypeCanon_zero`.
  - Restricted-type layer assignments for $r_3, r_4, r_5, r_9, r_{10}, r_{11}, r_{12}, r_{13},
    r_{14}$ (`main.tex:680-738`).

## Formalization Notes

None in Case 1; `Figure \ref{fig_t1}` (`Pictures/InductionConfigs1.pdf`) depicts the third-layer
configuration for $r_{12}$ as $t_1$ (`(a, v, y, w)` at `(0, 2, 0, 1)`), which matches the layer
stitching used here.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section AuxiliaryLayerVertices

private lemma exists_coord_ne_of_init_ne {d : ℕ} {u z : Fin (d + 1) → Fin 3}
    (h : Fin.init u ≠ Fin.init z) :
    ∃ j : Fin (d + 1), j ≠ Fin.last d ∧ u j ≠ z j := by
  have hk : ∃ k : Fin d, Fin.init u k ≠ Fin.init z k := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  obtain ⟨k, hk⟩ := hk
  exact ⟨k.castSucc, Fin.castSucc_ne_last k, hk⟩

private lemma exists_coord_ne_of_ne_last_eq {d : ℕ} {u z : Fin (d + 1) → Fin 3}
    (hne : u ≠ z) (hlast : u (Fin.last d) = z (Fin.last d)) :
    ∃ j : Fin (d + 1), j ≠ Fin.last d ∧ u j ≠ z j := by
  apply exists_coord_ne_of_init_ne
  intro hinit
  apply hne
  funext k
  refine Fin.lastCases hlast (fun i ↦ ?_) k
  exact congrFun hinit i

private lemma init_last_eq_of_row {d' : ℕ} {c : Config (d' + 2)}
    {sa sb sx sy : Fin 3} (hr : c.row (Fin.last d').castSucc = ![sa, sb, sx, sy]) :
    Fin.init c.a (Fin.last d') = sa ∧ Fin.init c.b (Fin.last d') = sb ∧
      Fin.init c.x (Fin.last d') = sx ∧ Fin.init c.y (Fin.last d') = sy := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Fin.init] using congrFun hr 0
  · simpa [Fin.init] using congrFun hr 1
  · simpa [Fin.init] using congrFun hr 2
  · simpa [Fin.init] using congrFun hr 3

private lemma exists_aux_layer_pair {d' : ℕ} (hd : 3 ≤ d') (c : Config (d' + 2))
    (sv sw : Fin 3) :
    ∃ v w : Fin (d' + 1) → Fin 3,
      v (Fin.last d') = sv ∧
      w (Fin.last d') = sw ∧
      v ≠ w ∧
      v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _) ∧
      w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _) ∧
      Fin.init v ≠ Fin.init w ∧
      Fin.init v ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
        Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _) ∧
      Fin.init w ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
        Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _) ∧
      (∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = Fin.init c.a j) ∧
      (∃ j₁ j₂ : Fin (d' + 1), j₁ ≠ j₂ ∧ j₁ ≠ Fin.last d' ∧ j₂ ≠ Fin.last d' ∧
        v j₁ = w j₁ ∧ v j₂ = w j₂) := by
  let a := Fin.init c.a
  let b := Fin.init c.b
  let x := Fin.init c.x
  let y := Fin.init c.y
  obtain ⟨v', w', hv'w', hv', hw', ⟨j₀, hj₀⟩, ⟨i₁, i₂, hi₁₂, hvw₁, hvw₂⟩⟩ :=
    (claim_auxiliary_coordinates_general hd (Fin.init a) (Fin.init b)
      (Fin.init x) (Fin.init y)).2
  let v := layerVert v' sv
  let w := layerVert w' sw
  obtain ⟨hvw, hv, hw⟩ := liftAuxPair_distinct_of_init a b x y v' w' hv'w' hv' hw' sv sw
  refine ⟨v, w, layerVert_last v' sv, layerVert_last w' sw, hvw, hv, hw, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [v, w] using hv'w'
  · simpa [v] using hv'
  · simpa [w] using hw'
  · refine ⟨j₀.castSucc, Fin.castSucc_ne_last j₀, ?_⟩
    simpa [v, a, Fin.init] using hj₀
  · refine ⟨i₁.castSucc, i₂.castSucc, (Fin.castSucc_injective d').ne hi₁₂,
      Fin.castSucc_ne_last i₁, Fin.castSucc_ne_last i₂, ?_, ?_⟩
    · simpa [v, w] using hvw₁
    · simpa [v, w] using hvw₂

end AuxiliaryLayerVertices

section LayerPhiLemmas

private def cfgL0 {d' : ℕ} (c : Config (d' + 2))
    (ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (v w : Fin (d' + 1) → Fin 3) (hvw : v ≠ w)
    (hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)) :
    Config (d' + 1) where
  a := v
  b := w
  x := Fin.init c.x
  y := Fin.init c.a
  a_ne_b := hvw
  a_ne_x := fun h ↦ hv (by simp [h])
  a_ne_y := fun h ↦ hv (by simp [h])
  b_ne_x := fun h ↦ hw (by simp [h])
  b_ne_y := fun h ↦ hw (by simp [h])
  x_ne_y := fun h ↦ ha_pref (by simp [h])

private def cfgL1 {d' : ℕ} (c : Config (d' + 2))
    (ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (v w : Fin (d' + 1) → Fin 3) (hvw : v ≠ w)
    (hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)) :
    Config (d' + 1) where
  a := w
  b := Fin.init c.b
  x := Fin.init c.a
  y := v
  a_ne_b := fun h ↦ hw (by simp [h])
  a_ne_x := fun h ↦ hw (by simp [h])
  a_ne_y := hvw.symm
  b_ne_x := fun h ↦ ha_pref (by simp [h])
  b_ne_y := fun h ↦ hv (by simp [h])
  x_ne_y := fun h ↦ hv (by simp [h])

private def cfgL2 {d' : ℕ} (c : Config (d' + 2))
    (ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (v w : Fin (d' + 1) → Fin 3) (hvw : v ≠ w)
    (hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)) :
    Config (d' + 1) where
  a := Fin.init c.a
  b := v
  x := Fin.init c.y
  y := w
  a_ne_b := fun h ↦ hv (by simp [h])
  a_ne_x := fun h ↦ ha_pref (by simp [h])
  a_ne_y := fun h ↦ hw (by simp [h])
  b_ne_x := fun h ↦ hv (by simp [h])
  b_ne_y := hvw
  x_ne_y := fun h ↦ hw (by simp [h])

private lemma covered_case1_layers {d' : ℕ} (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c)
    (ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (v w : Fin (d' + 1) → Fin 3) (hvw : v ≠ w)
    (hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _))
    (h0 : ∃ p₀ : Fin 4, IsPhi p₀ (cfgL0 c ha_pref v w hvw hv hw))
    (h1 : ∃ p₁ : Fin 4, IsPhi p₁ (cfgL1 c ha_pref v w hvw hv hw))
    (h2 : ∃ p₂ : Fin 4, IsPhi p₂ (cfgL2 c ha_pref v w hvw hv hw)) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, ha, hx, hb, hy, _⟩
  simp only [lastCoord_succ] at ha hx hb hy
  rcases h0 with ⟨p₀, hp₀⟩
  rcases h1 with ⟨p₁, hp₁⟩
  rcases h2 with ⟨p₂, hp₂⟩
  obtain ⟨ℓ₀, P₀, hP₀a, hP₀b, hP₀v⟩ := (covered_def _).mp (covered_of_isPhi hA p₀ hp₀)
  obtain ⟨ℓ₁, P₁, hP₁a, hP₁b, hP₁v⟩ := (covered_def _).mp (covered_of_isPhi hA p₁ hp₁)
  obtain ⟨ℓ₂, P₂, hP₂a, hP₂b, hP₂v⟩ := (covered_def _).mp (covered_of_isPhi hA p₂ hp₂)
  exact stitch_case1 c ha hb hx hy ha_pref v w hvw hv hw
    P₀ hP₀a hP₀b hP₀v P₁ hP₁a hP₁b hP₁v P₂ hP₂a hP₂b hP₂v

private lemma isPhi0_L0 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hsvx : v (Fin.last d') = Fin.init c.x (Fin.last d'))
    (hsvw : v (Fin.last d') ≠ w (Fin.last d'))
    (hsva : v (Fin.last d') ≠ Fin.init c.a (Fin.last d'))
    (hswa : w (Fin.last d') ≠ Fin.init c.a (Fin.last d'))
    (hnvw : Fin.init v ≠ Fin.init w)
    (hnv : Fin.init v ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j) :
    IsPhi 0 (cfgL0 c ha_pref v w hvw hv hw) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnv
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL0]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hsvx, hsvw, hsva, hswa,
    exists_coord_ne_of_init_ne hnvw,
    exists_coord_ne_of_init_ne hnv.2.2.1,
    exists_coord_ne_of_init_ne hnv.1,
    ⟨j, hj, Or.inl hj_eq.symm⟩⟩

private lemma isPhi3_L0_false {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hswx : w (Fin.last d') = Fin.init c.x (Fin.last d'))
    (hsvw : v (Fin.last d') ≠ w (Fin.last d'))
    (hsva : v (Fin.last d') ≠ Fin.init c.a (Fin.last d'))
    (hswa : w (Fin.last d') ≠ Fin.init c.a (Fin.last d'))
    (hnvw : Fin.init v ≠ Fin.init w)
    (hnw : Fin.init w ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j) :
    IsPhi 3 (cfgL0 c ha_pref v w hvw hv hw) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnw
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL0]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hswx, hsvw, hsva, hswa,
    exists_coord_ne_of_init_ne hnvw.symm,
    exists_coord_ne_of_init_ne hnw.2.2.1,
    exists_coord_ne_of_init_ne hnw.1,
    ⟨j, hj, Or.inl hj_eq⟩⟩

private lemma isPhi3_L0_true {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hswa : w (Fin.last d') = Fin.init c.a (Fin.last d'))
    (hsvw : v (Fin.last d') ≠ w (Fin.last d'))
    (hsvx : v (Fin.last d') ≠ Fin.init c.x (Fin.last d'))
    (hswx : w (Fin.last d') ≠ Fin.init c.x (Fin.last d'))
    (hnvw : Fin.init v ≠ Fin.init w)
    (hnw : Fin.init w ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j) :
    IsPhi 3 (cfgL0 c ha_pref v w hvw hv hw) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnw
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', true, ?_⟩
  simp only [↓reduceIte, cfgL0]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hswa, hsvw, hsvx, hswx,
    exists_coord_ne_of_init_ne hnvw.symm,
    exists_coord_ne_of_init_ne hnw.1,
    exists_coord_ne_of_init_ne hnw.2.2.1,
    ⟨j, hj, Or.inl hj_eq⟩⟩

private lemma isPhi2_L0 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hsvx : v (Fin.last d') = Fin.init c.x (Fin.last d'))
    (hswa : w (Fin.last d') = Fin.init c.a (Fin.last d'))
    (hsvw : v (Fin.last d') ≠ w (Fin.last d'))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = Fin.init c.a j) :
    IsPhi 2 (cfgL0 c ha_pref v w hvw hv hw) := by
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL0]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hsvx, hswa, hsvw, ⟨j, hj, Or.inl hj_eq⟩⟩

private lemma isPhi3_L1 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hsba : Fin.init c.b (Fin.last d') = Fin.init c.a (Fin.last d'))
    (hswb : w (Fin.last d') ≠ Fin.init c.b (Fin.last d'))
    (hswv : w (Fin.last d') ≠ v (Fin.last d'))
    (hsbv : Fin.init c.b (Fin.last d') ≠ v (Fin.last d'))
    (hnv : Fin.init v ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hnw : Fin.init w ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j) :
    IsPhi 3 (cfgL1 c ha_pref v w hvw hv hw) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_pref hnv hnw
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL1]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hsba, hswb, hswv, hsbv,
    exists_coord_ne_of_init_ne (Ne.symm hnw.2.1),
    exists_coord_ne_of_ne_last_eq (Ne.symm ha_pref.1) hsba,
    exists_coord_ne_of_init_ne (Ne.symm hnv.2.1),
    ⟨j, hj, Or.inr (Or.inr hj_eq.symm)⟩⟩

private lemma isPhi1_L1 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hswb : w (Fin.last d') = Fin.init c.b (Fin.last d'))
    (hswa : w (Fin.last d') ≠ Fin.init c.a (Fin.last d'))
    (hswv : w (Fin.last d') ≠ v (Fin.last d'))
    (hsav : Fin.init c.a (Fin.last d') ≠ v (Fin.last d'))
    (hnvw : Fin.init v ≠ Fin.init w)
    (hnw : Fin.init w ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hagr2 : ∃ j₁ j₂ : Fin (d' + 1), j₁ ≠ j₂ ∧ j₁ ≠ Fin.last d' ∧ j₂ ≠ Fin.last d' ∧
      v j₁ = w j₁ ∧ v j₂ = w j₂) :
    IsPhi 1 (cfgL1 c ha_pref v w hvw hv hw) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnw
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL1]
  obtain ⟨j₁, j₂, hj12, hj1, hj2, h1, h2⟩ := hagr2
  refine ⟨hswb, hswa, hswv, hsav, Or.inl ⟨exists_coord_ne_of_init_ne hnw.2.1,
    exists_coord_ne_of_init_ne hnw.1, exists_coord_ne_of_init_ne hnvw.symm⟩,
    j₁, j₂, hj12, hj1, hj2, Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)⟩

private lemma isPhi2_L1 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hswa : w (Fin.last d') = Fin.init c.a (Fin.last d'))
    (hsbv : Fin.init c.b (Fin.last d') = v (Fin.last d'))
    (hswb : w (Fin.last d') ≠ Fin.init c.b (Fin.last d'))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j) :
    IsPhi 2 (cfgL1 c ha_pref v w hvw hv hw) := by
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL1]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hswa, hsbv, hswb, ⟨j, hj, Or.inl hj_eq.symm⟩⟩

private lemma isPhi0_L2 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hsay : Fin.init c.a (Fin.last d') = Fin.init c.y (Fin.last d'))
    (hsav : Fin.init c.a (Fin.last d') ≠ v (Fin.last d'))
    (hsaw : Fin.init c.a (Fin.last d') ≠ w (Fin.last d'))
    (hsvw : v (Fin.last d') ≠ w (Fin.last d'))
    (hnv : Fin.init v ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hnw : Fin.init w ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j) :
    IsPhi 0 (cfgL2 c ha_pref v w hvw hv hw) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_pref hnv hnw
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL2]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hsay, hsav, hsaw, hsvw,
    exists_coord_ne_of_init_ne (Ne.symm hnv.1),
    exists_coord_ne_of_ne_last_eq ha_pref.2.2 hsay,
    exists_coord_ne_of_init_ne (Ne.symm hnw.1),
    ⟨j, hj, Or.inr (Or.inr hj_eq)⟩⟩

private lemma isPhi3_L2 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hsvy : v (Fin.last d') = Fin.init c.y (Fin.last d'))
    (hsav : Fin.init c.a (Fin.last d') ≠ v (Fin.last d'))
    (hsaw : Fin.init c.a (Fin.last d') ≠ w (Fin.last d'))
    (hsvw : v (Fin.last d') ≠ w (Fin.last d'))
    (hnvw : Fin.init v ≠ Fin.init w)
    (hnv : Fin.init v ∉ ({Fin.init (Fin.init c.a), Fin.init (Fin.init c.b),
      Fin.init (Fin.init c.x), Fin.init (Fin.init c.y)} : Set _))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = Fin.init c.a j) :
    IsPhi 3 (cfgL2 c ha_pref v w hvw hv hw) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnv
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, cfgL2]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hsvy, hsav, hsaw, hsvw,
    exists_coord_ne_of_init_ne hnv.1,
    exists_coord_ne_of_init_ne hnv.2.2.2,
    exists_coord_ne_of_init_ne hnvw,
    ⟨j, hj, Or.inl hj_eq.symm⟩⟩

private lemma isPhi2_L2 {d' : ℕ} {c : Config (d' + 2)}
    {ha_pref : Fin.init c.a ∉ ({Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {v w : Fin (d' + 1) → Fin 3} {hvw : v ≠ w}
    {hv : v ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    {hw : w ∉ ({Fin.init c.a, Fin.init c.b, Fin.init c.x, Fin.init c.y} : Set _)}
    (hsaw : Fin.init c.a (Fin.last d') = w (Fin.last d'))
    (hsvy : v (Fin.last d') = Fin.init c.y (Fin.last d'))
    (hsav : Fin.init c.a (Fin.last d') ≠ v (Fin.last d'))
    (hagr : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j) :
    IsPhi 2 (cfgL2 c ha_pref v w hvw hv hw) := by
  rw [isPhi_iff_exists_split]
  refine ⟨Fin.last d', true, ?_⟩
  simp only [↓reduceIte, cfgL2]
  obtain ⟨j, hj, hj_eq⟩ := hagr
  exact ⟨hsaw, hsvy, hsav, ⟨j, hj, Or.inr hj_eq⟩⟩

end LayerPhiLemmas

section CaseOneNormalizedRows

private lemma covered_r3 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 0, 1, 0]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, hnv, hnw, _, j₁, j₂, _, hj1, _, h1, _⟩ :=
    exists_aux_layer_pair hd c 1 2
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨0, ?_⟩ ⟨3, ?_⟩ ⟨0, ?_⟩
  · exact isPhi0_L0 (by rw [hsv, hsx]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsa]; decide) (by rw [hsw, hsa]; decide) hnvw hnv hagr_vw
  · exact isPhi3_L1 (by rw [hsb, hsa]) (by rw [hsw, hsb]; decide)
      (by rw [hsw, hsv]; decide) (by rw [hsb, hsv]; decide) hnv hnw hagr_vw
  · exact isPhi0_L2 (by rw [hsa, hsy]) (by rw [hsa, hsv]; decide)
      (by rw [hsa, hsw]; decide) (by rw [hsv, hsw]; decide) hnv hnw hagr_vw

private lemma covered_r4 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 0, 1, 1]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, hnv, hnw, hagr_va, j₁, j₂, _, hj1, _, h1, _⟩ :=
    exists_aux_layer_pair hd c 1 2
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨0, ?_⟩ ⟨3, ?_⟩ ⟨3, ?_⟩
  · exact isPhi0_L0 (by rw [hsv, hsx]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsa]; decide) (by rw [hsw, hsa]; decide) hnvw hnv hagr_vw
  · exact isPhi3_L1 (by rw [hsb, hsa]) (by rw [hsw, hsb]; decide)
      (by rw [hsw, hsv]; decide) (by rw [hsb, hsv]; decide) hnv hnw hagr_vw
  · exact isPhi3_L2 (by rw [hsv, hsy]) (by rw [hsa, hsv]; decide)
      (by rw [hsa, hsw]; decide) (by rw [hsv, hsw]; decide) hnvw hnv hagr_va

private lemma covered_r5 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 0, 1, 2]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, hnv, hnw, hagr_va, j₁, j₂, _, hj1, _, h1, _⟩ :=
    exists_aux_layer_pair hd c 2 1
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨3, ?_⟩ ⟨3, ?_⟩ ⟨3, ?_⟩
  · exact isPhi3_L0_false (by rw [hsw, hsx]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsa]; decide) (by rw [hsw, hsa]; decide) hnvw hnw hagr_vw
  · exact isPhi3_L1 (by rw [hsb, hsa]) (by rw [hsw, hsb]; decide)
      (by rw [hsw, hsv]; decide) (by rw [hsb, hsv]; decide) hnv hnw hagr_vw
  · exact isPhi3_L2 (by rw [hsv, hsy]) (by rw [hsa, hsv]; decide)
      (by rw [hsa, hsw]; decide) (by rw [hsv, hsw]; decide) hnvw hnv hagr_va

private lemma covered_r9 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 1, 1, 0]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, hnv, hnw, _, j₁, j₂, hj12, hj1, hj2, h1, h2⟩ :=
    exists_aux_layer_pair hd c 2 1
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  have hagr2 : ∃ i₁ i₂ : Fin (d' + 1), i₁ ≠ i₂ ∧ i₁ ≠ Fin.last d' ∧ i₂ ≠ Fin.last d' ∧
      v i₁ = w i₁ ∧ v i₂ = w i₂ := ⟨j₁, j₂, hj12, hj1, hj2, h1, h2⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨3, ?_⟩ ⟨1, ?_⟩ ⟨0, ?_⟩
  · exact isPhi3_L0_false (by rw [hsw, hsx]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsa]; decide) (by rw [hsw, hsa]; decide) hnvw hnw hagr_vw
  · exact isPhi1_L1 (by rw [hsw, hsb]) (by rw [hsw, hsa]; decide)
      (by rw [hsw, hsv]; decide) (by rw [hsa, hsv]; decide) hnvw hnw hagr2
  · exact isPhi0_L2 (by rw [hsa, hsy]) (by rw [hsa, hsv]; decide)
      (by rw [hsa, hsw]; decide) (by rw [hsv, hsw]; decide) hnv hnw hagr_vw

private lemma covered_r10 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 1, 1, 1]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, _, _, _, hagr_va, j₁, _, _, hj1, _, h1, _⟩ :=
    exists_aux_layer_pair hd c 1 0
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨2, ?_⟩ ⟨2, ?_⟩ ⟨2, ?_⟩
  · exact isPhi2_L0 (by rw [hsv, hsx]) (by rw [hsw, hsa]) (by rw [hsv, hsw]; decide) hagr_va
  · exact isPhi2_L1 (by rw [hsw, hsa]) (by rw [hsb, hsv]) (by rw [hsw, hsb]; decide) hagr_vw
  · exact isPhi2_L2 (by rw [hsa, hsw]) (by rw [hsv, hsy]) (by rw [hsa, hsv]; decide) hagr_vw

private lemma covered_r11 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 1, 1, 2]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, hnv, hnw, hagr_va,
      j₁, j₂, hj12, hj1, hj2, h1, h2⟩ :=
    exists_aux_layer_pair hd c 2 1
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  have hagr2 : ∃ i₁ i₂ : Fin (d' + 1), i₁ ≠ i₂ ∧ i₁ ≠ Fin.last d' ∧ i₂ ≠ Fin.last d' ∧
      v i₁ = w i₁ ∧ v i₂ = w i₂ := ⟨j₁, j₂, hj12, hj1, hj2, h1, h2⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨3, ?_⟩ ⟨1, ?_⟩ ⟨3, ?_⟩
  · exact isPhi3_L0_false (by rw [hsw, hsx]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsa]; decide) (by rw [hsw, hsa]; decide) hnvw hnw hagr_vw
  · exact isPhi1_L1 (by rw [hsw, hsb]) (by rw [hsw, hsa]; decide)
      (by rw [hsw, hsv]; decide) (by rw [hsa, hsv]; decide) hnvw hnw hagr2
  · exact isPhi3_L2 (by rw [hsv, hsy]) (by rw [hsa, hsv]; decide)
      (by rw [hsa, hsw]; decide) (by rw [hsv, hsw]; decide) hnvw hnv hagr_va

private lemma covered_r12 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 1, 2, 0]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, hnv, hnw, _, j₁, j₂, hj12, hj1, hj2, h1, h2⟩ :=
    exists_aux_layer_pair hd c 2 1
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  have hagr2 : ∃ i₁ i₂ : Fin (d' + 1), i₁ ≠ i₂ ∧ i₁ ≠ Fin.last d' ∧ i₂ ≠ Fin.last d' ∧
      v i₁ = w i₁ ∧ v i₂ = w i₂ := ⟨j₁, j₂, hj12, hj1, hj2, h1, h2⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨0, ?_⟩ ⟨1, ?_⟩ ⟨0, ?_⟩
  · exact isPhi0_L0 (by rw [hsv, hsx]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsa]; decide) (by rw [hsw, hsa]; decide) hnvw hnv hagr_vw
  · exact isPhi1_L1 (by rw [hsw, hsb]) (by rw [hsw, hsa]; decide)
      (by rw [hsw, hsv]; decide) (by rw [hsa, hsv]; decide) hnvw hnw hagr2
  · exact isPhi0_L2 (by rw [hsa, hsy]) (by rw [hsa, hsv]; decide)
      (by rw [hsa, hsw]; decide) (by rw [hsv, hsw]; decide) hnv hnw hagr_vw

private lemma covered_r13 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 1, 2, 1]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, _, hnw, _, j₁, _, _, hj1, _, h1, _⟩ :=
    exists_aux_layer_pair hd c 1 0
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨3, ?_⟩ ⟨2, ?_⟩ ⟨2, ?_⟩
  · exact isPhi3_L0_true (by rw [hsw, hsa]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsx]; decide) (by rw [hsw, hsx]; decide) hnvw hnw hagr_vw
  · exact isPhi2_L1 (by rw [hsw, hsa]) (by rw [hsb, hsv]) (by rw [hsw, hsb]; decide) hagr_vw
  · exact isPhi2_L2 (by rw [hsa, hsw]) (by rw [hsv, hsy]) (by rw [hsa, hsv]; decide) hagr_vw

private lemma covered_r14 {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1)) {c : Config (d' + 2)}
    (hc : IsTypeCanon 0 c) (hr : c.row (Fin.last d').castSucc = ![0, 1, 2, 2]) : c.Covered := by
  rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
  simp only [initPrefix_succ] at ha_pref
  obtain ⟨hsa, hsb, hsx, hsy⟩ := init_last_eq_of_row hr
  obtain ⟨v, w, hsv, hsw, hvw, hv, hw, hnvw, hnv, hnw, hagr_va,
      j₁, j₂, hj12, hj1, hj2, h1, h2⟩ :=
    exists_aux_layer_pair hd c 2 1
  have hagr_vw : ∃ j : Fin (d' + 1), j ≠ Fin.last d' ∧ v j = w j := ⟨j₁, hj1, h1⟩
  have hagr2 : ∃ i₁ i₂ : Fin (d' + 1), i₁ ≠ i₂ ∧ i₁ ≠ Fin.last d' ∧ i₂ ≠ Fin.last d' ∧
      v i₁ = w i₁ ∧ v i₂ = w i₂ := ⟨j₁, j₂, hj12, hj1, hj2, h1, h2⟩
  refine covered_case1_layers hA hc ha_pref v w hvw hv hw ⟨0, ?_⟩ ⟨1, ?_⟩ ⟨3, ?_⟩
  · exact isPhi0_L0 (by rw [hsv, hsx]) (by rw [hsv, hsw]; decide)
      (by rw [hsv, hsa]; decide) (by rw [hsw, hsa]; decide) hnvw hnv hagr_vw
  · exact isPhi1_L1 (by rw [hsw, hsb]) (by rw [hsw, hsa]; decide)
      (by rw [hsw, hsv]; decide) (by rw [hsa, hsv]; decide) hnvw hnw hagr2
  · exact isPhi3_L2 (by rw [hsv, hsy]) (by rw [hsa, hsv]; decide)
      (by rw [hsa, hsw]; decide) (by rw [hsv, hsw]; decide) hnvw hnv hagr_va

/-- Case 1 for canonical $t_1(d' + 2)$ configurations whose penultimate row is normalized and
separates $a$ from $x$ (covering the nine valid rows $r_3, r_4, r_5, r_9, r_{10}, r_{11}, r_{12},
r_{13}, r_{14}$). -/
theorem covered_of_isTypeCanon_zero_of_penult {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    {c : Config (d' + 2)} (hc : IsTypeCanon 0 c)
    (hft : firstTraversalRow (c.row (Fin.last d').castSucc) = c.row (Fin.last d').castSucc)
    (hax : c.a (Fin.last d').castSucc ≠ c.x (Fin.last d').castSucc) : c.Covered := by
  have h14 := row_fourteen_cases (c.row (Fin.last d').castSucc) hft
  rcases h14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd (by simpa using (congrFun h 0).trans (congrFun h 2).symm) hax
  · exact absurd (by simpa using (congrFun h 0).trans (congrFun h 2).symm) hax
  · exact covered_r3 hd hA hc h
  · exact covered_r4 hd hA hc h
  · exact covered_r5 hd hA hc h
  · exact absurd (by simpa using (congrFun h 0).trans (congrFun h 2).symm) hax
  · exact absurd (by simpa using (congrFun h 0).trans (congrFun h 2).symm) hax
  · exact absurd (by simpa using (congrFun h 0).trans (congrFun h 2).symm) hax
  · exact covered_r9 hd hA hc h
  · exact covered_r10 hd hA hc h
  · exact covered_r11 hd hA hc h
  · exact covered_r12 hd hA hc h
  · exact covered_r13 hd hA hc h
  · exact covered_r14 hd hA hc h

/-- Case 1 of the inductive step (`Proposition \ref{lem d-1aufd}` and `Lemma \ref{d-1aufd}`):
for every $d' \ge 3$, assuming $\mathcal{A}(d' + 1)$, every canonical configuration of type
$t_1(d' + 2)$ is covered. -/
theorem covered_of_isTypeCanon_zero {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    {c : Config (d' + 2)} (hc : IsTypeCanon 0 c) : c.Covered := by
  have hax_init : Fin.init c.a ≠ Fin.init c.x := by
    rcases (isTypeCanon_iff 0 c).mp hc with ⟨_, _, _, _, _, ha_pref⟩
    simp only [initPrefix_succ, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_pref
    exact ha_pref.2.1
  have hj : ∃ j : Fin (d' + 1), c.a j.castSucc ≠ c.x j.castSucc := by
    by_contra hall
    push Not at hall
    exact hax_init (funext hall)
  obtain ⟨j, hjne⟩ := hj
  have hd_pos : 0 < d' + 1 := Nat.succ_pos d'
  let c' := permutePenultAndNormalizeRow hd_pos j c
  have hsym : SymEquiv c c' := symEquiv_permutePenultAndNormalizeRow hd_pos j c
  have hc' : IsTypeCanon 0 c' :=
    (isTypeCanon_permutePenultAndNormalizeRow hd_pos j c 0).mpr hc
  have hpen : (⟨d' + 1 - 1, by omega⟩ : Fin (d' + 2)) = (Fin.last d').castSucc :=
    Fin.ext (by simp)
  have hft : firstTraversalRow (c'.row (Fin.last d').castSucc) = c'.row (Fin.last d').castSucc := by
    rw [← hpen]
    exact permutePenultAndNormalizeRow_penult_firstTraversal hd_pos j c
  have hax' : c'.a (Fin.last d').castSucc ≠ c'.x (Fin.last d').castSucc := by
    rw [← hpen]
    intro heq
    apply hjne
    have hrow_eq : c'.row ⟨d' + 1 - 1, by omega⟩ 0 = c'.row ⟨d' + 1 - 1, by omega⟩ 2 := by
      simpa using heq
    have horig := (permutePenultAndNormalizeRow_penult_eq_iff hd_pos j c 0 2).mp hrow_eq
    simpa using horig
  exact (symEquiv_iff_covered hsym).mpr
    (covered_of_isTypeCanon_zero_of_penult hd hA hc' hft hax')

end CaseOneNormalizedRows

end Papers.arxiv_2406_00401
