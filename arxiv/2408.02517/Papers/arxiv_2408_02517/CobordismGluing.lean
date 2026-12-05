module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.SurfaceGluing

/-!
# Gluing and Transitivity of Orientable Dome Cobordisms

This module formalizes equilateral boundary-collar gluing of orientable domes along shared
integral curves and transitivity of orientable rhombus equivalence from Sections 1–2 of Robert
Miranda's *Cobordism of Domes Over Curves* (arXiv:2408.02517).

## Main declarations

* Gluing orientable domes along shared boundary components: `HasOrientableDome.glue`,
  `HasOrientableDome.glueRightFamily`.
* Transitivity of orientable rhombus equivalence: `IsOrientablyRhombusEquiv.trans`,
  `IsOrientablyRhombusEquiv.trans_cobordantToRhombi`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 1 (`lines 82–97`): orientable dome cobordism and gluing along shared boundary components.
* Section 2 (`lines 108–125`): transitivity of orientable rhombus equivalence via collar gluing.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

private theorem exists_equilateral_apex {A B : E3} (hAB : dist A B = 1) :
    ∃ C : E3, dist A C = 1 ∧ dist C B = 1 := by
  let e : E3 := B - A
  have he1 : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hAB, one_pow]
  have he_coord : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 + e.ofLp 2 ^ 2 = 1 := by
    have h := he1
    rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simp only [← sq] at h
    linarith
  have hu_ex : ∃ u : E3, ⟪u, u⟫_ℝ = 1 ∧ ⟪u, e⟫_ℝ = 0 := by
    by_cases h01 : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 = 0
    · refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, ?_⟩
      · rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three]; simp
      · rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three]; simp; nlinarith
    · let r := Real.sqrt (e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2)
      have hpos : 0 < e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 := by positivity
      have hr2 : r ^ 2 = e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨WithLp.toLp 2 ![-e.ofLp 1 / r, e.ofLp 0 / r, 0], ?_, ?_⟩
      · rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero]
        calc (-e.ofLp 1 / r) * (-e.ofLp 1 / r) + (e.ofLp 0 / r) * (e.ofLp 0 / r)
            = (e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2) / r ^ 2 := by ring
          _ = 1 := by rw [hr2, div_self h01]
      · rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
  obtain ⟨u, hu1, hue⟩ := hu_ex
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨A + ((1 / 2 : ℝ) • e + (Real.sqrt 3 / 2 : ℝ) • u), ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm u e, hue, hu1, he1]
    simp only [starRingEnd_apply, star_trivial]; linear_combination (1 / 4 : ℝ) * hsq3
  · have hCB : A + ((1 / 2 : ℝ) • e + (Real.sqrt 3 / 2 : ℝ) • u) - B =
        (-1 / 2 : ℝ) • e + (Real.sqrt 3 / 2 : ℝ) • u := by dsimp [e]; module
    rw [dist_eq_norm, hCB, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm u e, hue, hu1, he1]
    simp only [starRingEnd_apply, star_trivial]; linear_combination (1 / 4 : ℝ) * hsq3

private noncomputable def collarApex {n : ℕ} (η : IntegralCurve n) (k : Fin n) : E3 :=
  Classical.choose (exists_equilateral_apex (η.unit_edge k))
private theorem collarApex_left {n : ℕ} (η : IntegralCurve n) (k : Fin n) :
    dist (η.vertex k) (collarApex η k) = 1 :=
  (Classical.choose_spec (exists_equilateral_apex (η.unit_edge k))).1
private theorem collarApex_right {n : ℕ} (η : IntegralCurve n) (k : Fin n) :
    dist (collarApex η k) (η.vertex (nextIdx k)) = 1 :=
  (Classical.choose_spec (exists_equilateral_apex (η.unit_edge k))).2

private noncomputable def subdivideCurve {n : ℕ} (η : IntegralCurve n) : IntegralCurve (n + n) where
  vertex m := if h : m.1 % 2 = 0 then η.vertex ⟨m.1 / 2, by omega⟩
    else collarApex η ⟨m.1 / 2, by omega⟩
  unit_edge m := by
    have hm2 := m.2
    have hmod : (nextIdx m).1 = if m.1 + 1 < n + n then m.1 + 1 else 0 := by
      rw [nextIdx_val]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : m.1 + 1 = n + n := by omega
        rw [heq, Nat.mod_self]
    by_cases hpar : m.1 % 2 = 0
    · have h1 : (nextIdx m).1 = m.1 + 1 := by split_ifs at hmod <;> omega
      have hpar' : ¬ (nextIdx m).1 % 2 = 0 := by omega
      simp only [dite_eq_left hpar, dite_eq_right hpar']
      have hidx : (⟨(nextIdx m).1 / 2, by omega⟩ : Fin n) = ⟨m.1 / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact collarApex_left η ⟨m.1 / 2, by omega⟩
    · have hpar' : (nextIdx m).1 % 2 = 0 := by split_ifs at hmod <;> omega
      simp only [dite_eq_right hpar, dite_eq_left hpar']
      have hidx : (⟨(nextIdx m).1 / 2, by omega⟩ : Fin n) = nextIdx ⟨m.1 / 2, by omega⟩ := by
        ext; dsimp only; split_ifs at hmod with hlt
        · have heq : (m.1 + 1) / 2 = m.1 / 2 + 1 := by omega
          simp only [hmod, heq, nextIdx_val]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        · have heq : m.1 + 1 = n + n := by omega
          have heq2 : m.1 / 2 + 1 = n := by omega
          simp only [hmod, nextIdx_val, heq2, Nat.mod_self]
      rw [hidx]; exact collarApex_right η ⟨m.1 / 2, by omega⟩

private noncomputable def collarEquivV (n : ℕ) :
    Fin 2 × Fin n ≃ Fin (Fintype.card (Fin 2 × Fin n)) := by
  classical exact Fintype.equivFin (Fin 2 × Fin n)
private noncomputable def collarEquivE (n : ℕ) :
    Fin 6 × Fin n ≃ Fin (Fintype.card (Fin 6 × Fin n)) := by
  classical exact Fintype.equivFin (Fin 6 × Fin n)
private def collarRevRaw {n : ℕ} : Fin 6 × Fin n → Fin 6 × Fin n
  | (0, k) => (3, k) | (1, k) => (4, k) | (2, k) => (5, k)
  | (3, k) => (0, k) | (4, k) => (1, k) | (5, k) => (2, k)
private def collarSrcRaw {n : ℕ} : Fin 6 × Fin n → Fin 2 × Fin n
  | (0, k) => (0, k) | (1, k) => (1, k) | (2, k) => (0, nextIdx k)
  | (3, k) => (1, k) | (4, k) => (0, nextIdx k) | (5, k) => (0, k)
private def collarDstRaw {n : ℕ} : Fin 6 × Fin n → Fin 2 × Fin n
  | (0, k) => (1, k) | (1, k) => (0, nextIdx k) | (2, k) => (0, k)
  | (3, k) => (0, k) | (4, k) => (1, k) | (5, k) => (0, nextIdx k)

private noncomputable def collarTri {n : ℕ} (t : Fin n) :
    Fin 3 → Fin (Fintype.card (Fin 6 × Fin n))
  | ⟨0, _⟩ => collarEquivE n (0, t)
  | ⟨1, _⟩ => collarEquivE n (1, t)
  | ⟨2, _⟩ => collarEquivE n (2, t)

private noncomputable def collarBdry0 (n : ℕ) : List (Fin (Fintype.card (Fin 6 × Fin n))) :=
  List.ofFn fun m : Fin (n + n) ↦ if h : m.1 % 2 = 0 then collarEquivE n (0, ⟨m.1 / 2, by omega⟩)
    else collarEquivE n (1, ⟨m.1 / 2, by omega⟩)

private noncomputable def collarBdry1 (n : ℕ) : List (Fin (Fintype.card (Fin 6 × Fin n))) :=
  List.ofFn fun k : Fin n ↦ collarEquivE n (2, prevIdx (revIdx k))

private noncomputable def collarRev {n : ℕ} (e : Fin (Fintype.card (Fin 6 × Fin n))) :
    Fin (Fintype.card (Fin 6 × Fin n)) :=
  collarEquivE n (collarRevRaw ((collarEquivE n).symm e))

private theorem collarTri_count (n : ℕ) (b : Fin 6) (k₀ : Fin n) :
    (∑ t : Fin n, ∑ j : Fin 3, if collarTri t j = collarEquivE n (b, k₀) then 1 else 0) =
      if b = 0 ∨ b = 1 ∨ b = 2 then 1 else 0 := by
  classical
  simp only [Fin.sum_univ_three, collarTri, (collarEquivE n).injective.eq_iff,
    Finset.sum_add_distrib, Prod.mk.injEq]
  fin_cases b <;> simp [Finset.sum_ite_eq']

private theorem collarBdry0_count (n : ℕ) (b : Fin 6) (k₀ : Fin n) :
    ((collarBdry0 n).map collarRev).count (collarEquivE n (b, k₀)) =
      if b = 3 ∨ b = 4 then 1 else 0 := by
  classical
  dsimp only [collarBdry0]
  rw [List.map_ofFn, List.count_ofFn]
  fin_cases b <;> dsimp only
  · rw [ite_eq_right (by decide)]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m _ ↦ ?_)
    dsimp only [Function.comp_def]
    split_ifs <;> simp [collarRev, collarRevRaw, (collarEquivE n).injective.eq_iff]
  · rw [ite_eq_right (by decide)]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m _ ↦ ?_)
    dsimp only [Function.comp_def]
    split_ifs <;> simp [collarRev, collarRevRaw, (collarEquivE n).injective.eq_iff]
  · rw [ite_eq_right (by decide)]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m _ ↦ ?_)
    dsimp only [Function.comp_def]
    split_ifs <;> simp [collarRev, collarRevRaw, (collarEquivE n).injective.eq_iff]
  · rw [ite_eq_left (by decide), Finset.card_eq_one]
    refine ⟨⟨2 * k₀.1, by omega⟩, ?_⟩; ext m
    simp only [Function.comp_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    split_ifs <;> simp [collarRev, collarRevRaw, (collarEquivE n).injective.eq_iff,
      Fin.ext_iff] <;> omega
  · rw [ite_eq_left (by decide), Finset.card_eq_one]
    refine ⟨⟨2 * k₀.1 + 1, by omega⟩, ?_⟩; ext m
    simp only [Function.comp_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    split_ifs <;> simp [collarRev, collarRevRaw, (collarEquivE n).injective.eq_iff,
      Fin.ext_iff] <;> omega
  · rw [ite_eq_right (by decide)]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m _ ↦ ?_)
    dsimp only [Function.comp_def]
    split_ifs <;> simp [collarRev, collarRevRaw, (collarEquivE n).injective.eq_iff]

private theorem collarBdry1_count (n : ℕ) (b : Fin 6) (k₀ : Fin n) :
    ((collarBdry1 n).map collarRev).count (collarEquivE n (b, k₀)) =
      if b = 5 then 1 else 0 := by
  classical
  dsimp only [collarBdry1]
  rw [List.map_ofFn, List.count_ofFn]
  by_cases hb : b = 5
  · subst hb
    rw [ite_eq_left rfl, Finset.card_eq_one]
    refine ⟨revIdx (nextIdx k₀), ?_⟩; ext k
    simp only [Function.comp_def, collarRev, Equiv.symm_apply_apply, collarRevRaw,
      (collarEquivE n).injective.eq_iff, Prod.mk.injEq, true_and, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_,
      fun hk ↦ by subst hk; rw [revIdx_revIdx, prevIdx_nextIdx]⟩
    have h1 := congrArg (fun x ↦ revIdx (nextIdx x)) hk
    rwa [nextIdx_prevIdx, revIdx_revIdx] at h1
  · rw [ite_eq_right hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    simp only [Function.comp_def, collarRev, Equiv.symm_apply_apply, collarRevRaw,
      (collarEquivE n).injective.eq_iff, Prod.mk.injEq]
    exact fun h ↦ hb h.1.symm

private theorem fin_cast_val {a b : ℕ} (h : a = b) (j : Fin a) :
    (h ▸ j : Fin b).1 = j.1 := by subst h; rfl
private theorem cast_curve_vertex {a b : ℕ} (h : a = b) (γ : IntegralCurve b) (k : Fin a) :
    (h.symm ▸ γ : IntegralCurve a).vertex k = γ.vertex (h ▸ k) := by subst h; rfl
private theorem curve_vertex_eq_of_idx {ι : Type*} {L : ι → ℕ} (γ : ∀ i, IntegralCurve (L i))
    {i₁ i₂ : ι} (hi : i₁ = i₂) (k₁ : Fin (L i₁)) (k₂ : Fin (L i₂)) (hk : k₁.1 = k₂.1) :
    (γ i₁).vertex k₁ = (γ i₂).vertex k₂ := by subst hi; exact congrArg (γ i₁).vertex (Fin.ext hk)
private theorem curve_vertex_eq_of_idx_cast {ι : Type*} {L : ι → ℕ} (γ : ∀ i, IntegralCurve (L i))
    {i₁ i₂ : ι} (hi : i₁ = i₂) {n₀ : ℕ} (h₁ : n₀ = L i₁) (h₂ : n₀ = L i₂) (j : Fin n₀) :
    (γ i₁).vertex (h₁ ▸ j) = (γ i₂).vertex (h₂ ▸ j) := by subst hi; rfl
private theorem unionLengths_left {m₁ m₂ : ℕ} (L₁ : Fin m₁ → ℕ) (L₂ : Fin m₂ → ℕ)
    (i : Fin (m₁ + m₂)) (hi : i.1 < m₁) : unionLengths L₁ L₂ i = L₁ ⟨i.1, hi⟩ := dite_eq_left hi
private theorem unionLengths_right {m₁ m₂ : ℕ} (L₁ : Fin m₁ → ℕ) (L₂ : Fin m₂ → ℕ)
    (i : Fin (m₁ + m₂)) (hi : ¬ i.1 < m₁) :
    unionLengths L₁ L₂ i = L₂ ⟨i.1 - m₁, by omega⟩ := dite_eq_right hi
private theorem unionCurves_vertex_left {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    (i : Fin (m₁ + m₂)) (hi : i.1 < m₁) (k : Fin (unionLengths L₁ L₂ i)) :
    (unionCurves γ₁ γ₂ i).vertex k =
      (γ₁ ⟨i.1, hi⟩).vertex ((unionLengths_left L₁ L₂ i hi) ▸ k) := by
  have huc : unionCurves γ₁ γ₂ i = (if hi' : i.1 < m₁ then
      (unionLengths_left L₁ L₂ i hi').symm ▸ γ₁ ⟨i.1, hi'⟩
    else (unionLengths_right L₁ L₂ i hi').symm ▸ γ₂ ⟨i.1 - m₁, by omega⟩) := rfl
  rw [huc, dite_eq_left hi]
  exact cast_curve_vertex (unionLengths_left L₁ L₂ i hi) (γ₁ ⟨i.1, hi⟩) k
private theorem unionCurves_vertex_right {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    (i : Fin (m₁ + m₂)) (hi : ¬ i.1 < m₁) (k : Fin (unionLengths L₁ L₂ i)) :
    (unionCurves γ₁ γ₂ i).vertex k =
      (γ₂ ⟨i.1 - m₁, by omega⟩).vertex ((unionLengths_right L₁ L₂ i hi) ▸ k) := by
  have huc : unionCurves γ₁ γ₂ i = (if hi' : i.1 < m₁ then
      (unionLengths_left L₁ L₂ i hi').symm ▸ γ₁ ⟨i.1, hi'⟩
    else (unionLengths_right L₁ L₂ i hi').symm ▸ γ₂ ⟨i.1 - m₁, by omega⟩) := rfl
  rw [huc, dite_eq_right hi]
  exact cast_curve_vertex (unionLengths_right L₁ L₂ i hi) (γ₂ ⟨i.1 - m₁, by omega⟩) k
private theorem fin_append_castAdd {k₁ k₂ : ℕ} {α : Type*} (ρ₁ : Fin k₁ → α) (ρ₂ : Fin k₂ → α)
    (m : ℕ) (hm : m < k₁) (hm' : m < k₁ + k₂) : Fin.append ρ₁ ρ₂ ⟨m, hm'⟩ = ρ₁ ⟨m, hm⟩ := by
  rw [(Fin.ext rfl : (⟨m, hm'⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ ⟨m, hm⟩), Fin.append_left]
private theorem fin_append_natAdd {k₁ k₂ : ℕ} {α : Type*} (ρ₁ : Fin k₁ → α) (ρ₂ : Fin k₂ → α)
    (m : ℕ) (hm : ¬ m < k₁) (hm' : m < k₁ + k₂) :
    Fin.append ρ₁ ρ₂ ⟨m, hm'⟩ = ρ₂ ⟨m - k₁, by omega⟩ := by
  rw [(Fin.ext (by dsimp; omega) :
    (⟨m, hm'⟩ : Fin (k₁ + k₂)) = Fin.natAdd k₁ ⟨m - k₁, by omega⟩), Fin.append_right]
private theorem getElem_of_eq_ofFn {α : Type*} {n : ℕ} {L : List α} {f : Fin n → α}
    (hL : L = List.ofFn f) (idx : Fin L.length) : L[idx] = f ⟨idx.1, by
      have h1 := congrArg List.length hL; rw [List.length_ofFn] at h1; have := idx.2; omega⟩ := by
  subst hL; rw [Fin.getElem_fin, List.getElem_ofFn]
private theorem prevIdx_revIdx_bijective (n : ℕ) :
    Function.Bijective (fun j : Fin n ↦ prevIdx (revIdx j)) :=
  (prevIdx_bijective n).comp (revIdx_bijective n)
private theorem count_map_rev {m : ℕ} (S : OrientedGraphSurface m) (L : List (Fin S.numEdges))
    (e : Fin S.numEdges) : (L.map S.rev).count e = L.count (S.rev e) := by
  have h := List.count_map_of_injective L S.rev (Function.Involutive.injective S.rev_rev) (S.rev e)
  rwa [S.rev_rev] at h
private def flipTri {m : ℕ} (S : OrientedGraphSurface m) (t : Fin S.numTris) (k : Fin 3) :
    Fin S.numEdges := match k with
  | ⟨0, _⟩ => S.rev (S.tri t 0) | ⟨1, _⟩ => S.rev (S.tri t 2) | ⟨2, _⟩ => S.rev (S.tri t 1)
private def flipBdry {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m) : List (Fin S.numEdges) :=
  List.ofFn (fun k : Fin (S.bdry i).length ↦ S.rev ((S.bdry i)[prevIdx (revIdx k)]))
private def flipOrientation {m : ℕ} (S : OrientedGraphSurface m) : OrientedGraphSurface m where
  numVerts := S.numVerts; numEdges := S.numEdges; rev := S.rev; rev_rev := S.rev_rev
  rev_ne := S.rev_ne; src := S.src; dst := S.dst; src_rev := S.src_rev; numTris := S.numTris
  tri := flipTri S
  tri_closed t k := by
    fin_cases k
    · rw [(by decide : nextIdx (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩)]
      simp only [flipTri, S.dst_rev, S.src_rev]; exact (S.tri_closed t 2).symm
    · rw [(by decide : nextIdx (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩)]
      simp only [flipTri, S.dst_rev, S.src_rev]; exact (S.tri_closed t 1).symm
    · rw [(by decide : nextIdx (⟨2, by omega⟩ : Fin 3) = ⟨0, by omega⟩)]
      simp only [flipTri, S.dst_rev, S.src_rev]; exact (S.tri_closed t 0).symm
  bdry := flipBdry S
  bdry_nonempty i h := S.bdry_nonempty i (List.length_eq_zero_iff.mp (by
    have hl := congrArg List.length h; simpa [flipBdry] using hl))
  bdry_closed i j := by
    let j' : Fin (S.bdry i).length := ⟨j.1, by simpa [flipBdry] using j.2⟩
    have hnj : (⟨(nextIdx j).1, by simpa [flipBdry] using (nextIdx j).2⟩ :
        Fin (S.bdry i).length) = nextIdx j' := by
      ext; simp only [nextIdx_val]; congr 1; simp [flipBdry]
    rw [getElem_of_eq_ofFn (rfl : flipBdry S i = _),
      getElem_of_eq_ofFn (rfl : flipBdry S i = _), hnj, S.dst_rev, S.src_rev]
    have hbdry_eq : (S.bdry i)[prevIdx (revIdx (nextIdx j'))] =
        (S.bdry i)[prevIdx (prevIdx (revIdx j'))] :=
      congrArg (fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k]) (by rw [revIdx_nextIdx])
    have hnext_eq : (S.bdry i)[nextIdx (prevIdx (prevIdx (revIdx j')))] =
        (S.bdry i)[prevIdx (revIdx j')] :=
      congrArg (fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k]) (nextIdx_prevIdx _)
    change S.src ((S.bdry i)[prevIdx (revIdx j')]) =
      S.dst ((S.bdry i)[prevIdx (revIdx (nextIdx j'))])
    rw [hbdry_eq, S.bdry_closed i (prevIdx (prevIdx (revIdx j'))), hnext_eq]
  oriented_edge_count e := by
    have hiff : ∀ x, (S.rev x = e) ↔ (x = S.rev e) :=
      fun x ↦ ⟨fun h ↦ by rw [← h, S.rev_rev], fun h ↦ by rw [h, S.rev_rev]⟩
    have htri : (∑ t : Fin S.numTris, ∑ k : Fin 3, if flipTri S t k = e then 1 else 0) =
        ∑ t : Fin S.numTris, ∑ k : Fin 3, if S.tri t k = S.rev e then 1 else 0 :=
      Finset.sum_congr rfl fun t _ ↦ by simp only [Fin.sum_univ_three, flipTri, hiff]; omega
    have hbdry : (∑ i : Fin m, ((flipBdry S i).map S.rev).count e) =
        ∑ i : Fin m, ((S.bdry i).map S.rev).count (S.rev e) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [count_map_rev, count_map_rev, S.rev_rev]; dsimp only [flipBdry]; rw [List.count_ofFn]
      have hbij := prevIdx_revIdx_bijective (S.bdry i).length
      have hcnt : (Finset.univ.filter fun k : Fin (S.bdry i).length ↦
          S.rev ((S.bdry i)[prevIdx (revIdx k)]) = S.rev e).card =
          (Finset.univ.filter fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k.1] = e).card := by
        refine Finset.card_bij (fun k _ ↦ prevIdx (revIdx k))
          (fun _ hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact (Function.Involutive.injective S.rev_rev) hk)
          (fun _ _ _ _ h ↦ hbij.1 h) (fun k hk ↦ ?_)
        obtain ⟨k₀, rfl⟩ := hbij.2 k; refine ⟨k₀, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hk ⊢; rw [hk]
      rw [hcnt, ← List.count_ofFn (f := fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k.1]),
        List.ofFn_getElem]
    rw [htri, hbdry]; exact S.oriented_edge_count (S.rev e)
private theorem flipBdry_vertex_eq {m n : ℕ} (S : OrientedGraphSurface m)
    (v : Fin S.numVerts → E3) (i : Fin m) {γ : IntegralCurve n}
    (hlen : (S.bdry i).length = n) (rev : Bool)
    (hv : ∀ j : Fin n, v (S.src ((S.bdry i)[hlen.symm ▸ j])) =
      (if rev then γ.reverse else γ).vertex j) (j : Fin n) :
    v ((flipOrientation S).src (((flipOrientation S).bdry i)[
      (show ((flipOrientation S).bdry i).length = n by simp [flipOrientation, flipBdry,
        hlen]).symm ▸ j])) = (if !rev then γ.reverse else γ).vertex j := by
  let hlen' : ((flipOrientation S).bdry i).length = n := by simp [flipOrientation, flipBdry, hlen]
  let j' : Fin (S.bdry i).length := ⟨j.1, hlen ▸ j.2⟩
  change v (S.src ((flipBdry S i)[hlen'.symm ▸ j])) = _
  simp only [flipBdry, Fin.getElem_fin, List.getElem_ofFn, S.src_rev]
  have hidx_eq : (⟨(hlen'.symm ▸ j).1, by rw [fin_cast_val]; exact hlen ▸ j.2⟩ :
      Fin (S.bdry i).length) = j' := Fin.ext (fin_cast_val hlen'.symm j)
  rw [hidx_eq, ← Fin.getElem_fin, S.bdry_closed i (prevIdx (revIdx j'))]
  have hbdry_eq : (S.bdry i)[nextIdx (prevIdx (revIdx j'))] =
      (S.bdry i)[hlen.symm ▸ revIdx j] :=
    congrArg (fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k])
      (Fin.ext (by simp [nextIdx_prevIdx, revIdx_val, fin_cast_val, hlen, j']))
  rw [hbdry_eq, hv (revIdx j)]; cases rev <;> simp
private theorem flipBdry_simple {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m)
    (hsim : ∀ e ∈ S.bdry i, S.rev e ∉ S.bdry i) :
    ∀ e ∈ (flipOrientation S).bdry i, (flipOrientation S).rev e ∉ (flipOrientation S).bdry i := by
  intro e he hrev; dsimp only [flipOrientation, flipBdry] at he hrev
  obtain ⟨k₁, rfl⟩ := List.mem_ofFn.mp he; obtain ⟨k₂, hk₂⟩ := List.mem_ofFn.mp hrev
  rw [S.rev_rev] at hk₂; exact hsim _ (List.getElem_mem _) (hk₂ ▸ List.getElem_mem _)
private theorem bdry_reindex_vertex {m n₀ n' : ℕ} (S : OrientedGraphSurface m)
    (v : Fin S.numVerts → E3) (idx : Fin m) {γ₀ : IntegralCurve n₀} {γ' : IntegralCurve n'}
    (hL : n₀ = n') (huc : ∀ k : Fin n₀, γ₀.vertex k = γ'.vertex (hL ▸ k))
    (hlen : (S.bdry idx).length = n₀) (rev : Bool)
    (hv : ∀ j : Fin n₀, v (S.src ((S.bdry idx)[hlen.symm ▸ j])) =
      (if rev then γ₀.reverse else γ₀).vertex j) (k : Fin n') :
    v (S.src ((S.bdry idx)[(hlen.trans hL).symm ▸ k])) =
      (if rev then γ'.reverse else γ').vertex k := by
  have hbdry_eq : (S.bdry idx)[(hlen.trans hL).symm ▸ k] =
      (S.bdry idx)[hlen.symm ▸ (hL.symm ▸ k)] :=
    congrArg (fun j : Fin (S.bdry idx).length ↦ (S.bdry idx)[j]) (Fin.ext (by simp [fin_cast_val]))
  rw [hbdry_eq, hv (hL.symm ▸ k)]; cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [huc (hL.symm ▸ k)]; exact congrArg γ'.vertex (Fin.ext (by simp [fin_cast_val]))
  · simp only [↓reduceIte, IntegralCurve.reverse_vertex]; rw [huc (revIdx (hL.symm ▸ k))]
    exact congrArg γ'.vertex (Fin.ext (by simp [revIdx_val, fin_cast_val, hL]))

private noncomputable def collarSurface (n : ℕ) (hn : 1 ≤ n) : OrientedGraphSurface 2 where
  numVerts := Fintype.card (Fin 2 × Fin n)
  numEdges := Fintype.card (Fin 6 × Fin n)
  rev := collarRev
  rev_rev e := by
    dsimp only [collarRev]
    rcases h : (collarEquivE n).symm e with ⟨b, k⟩
    rw [Equiv.symm_apply_apply]
    have he : collarEquivE n (b, k) = e := ((Equiv.symm_apply_eq (collarEquivE n)).mp h).symm
    clear h
    fin_cases b <;> dsimp only at * <;> simp only [collarRevRaw] <;> exact he
  rev_ne e h := by
    have h1 := congrArg (collarEquivE n).symm h; dsimp only [collarRev] at h1
    rw [Equiv.symm_apply_apply] at h1
    rcases hEr : (collarEquivE n).symm e with ⟨b, k⟩
    rw [hEr] at h1
    fin_cases b <;> simp [collarRevRaw] at h1
  src e := collarEquivV n (collarSrcRaw ((collarEquivE n).symm e))
  dst e := collarEquivV n (collarDstRaw ((collarEquivE n).symm e))
  src_rev e := by
    dsimp only [collarRev]; rw [Equiv.symm_apply_apply]
    rcases (collarEquivE n).symm e with ⟨b, k⟩; fin_cases b <;> rfl
  numTris := n
  tri := collarTri
  tri_closed t j := by
    fin_cases j
    · have h0 : nextIdx (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := Fin.ext (by simp [nextIdx_val])
      rw [h0]; simp [collarTri, collarSrcRaw, collarDstRaw]
    · have h1 : nextIdx (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := Fin.ext (by simp [nextIdx_val])
      rw [h1]; simp [collarTri, collarSrcRaw, collarDstRaw]
    · have h2 : nextIdx (⟨2, by omega⟩ : Fin 3) = ⟨0, by omega⟩ := Fin.ext (by simp [nextIdx_val])
      rw [h2]; simp [collarTri, collarSrcRaw, collarDstRaw]
  bdry := ![collarBdry0 n, collarBdry1 n]
  bdry_nonempty i := by
    fin_cases i <;>
      (intro h; have := congrArg List.length h; simp [collarBdry0, collarBdry1] at this; omega)
  bdry_closed i := by
    refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ j.elim0) i') i
    · simp only [Matrix.cons_val_zero]; intro j
      rw [getElem_of_eq_ofFn (rfl : collarBdry0 n = collarBdry0 n),
        getElem_of_eq_ofFn (rfl : collarBdry0 n = collarBdry0 n)]
      let m : Fin (n + n) := ⟨j.1, by
        have h1 : (collarBdry0 n).length = n + n := by dsimp [collarBdry0]; exact List.length_ofFn
        omega⟩
      have hnextj : (nextIdx j).1 = (nextIdx m).1 := by
        simp only [m, nextIdx_val]; congr 1; dsimp [collarBdry0]; exact List.length_ofFn
      have hmod : (nextIdx m).1 = if m.1 + 1 < n + n then m.1 + 1 else 0 := by
        rw [nextIdx_val]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq : m.1 + 1 = n + n := by omega
          rw [heq, Nat.mod_self]
      change collarEquivV n (collarDstRaw ((collarEquivE n).symm
          (if h : m.1 % 2 = 0 then collarEquivE n (0, ⟨m.1 / 2, by omega⟩)
            else collarEquivE n (1, ⟨m.1 / 2, by omega⟩)))) =
        collarEquivV n (collarSrcRaw ((collarEquivE n).symm
          (if h : (nextIdx j).1 % 2 = 0 then collarEquivE n (0, ⟨(nextIdx j).1 / 2, by omega⟩)
            else collarEquivE n (1, ⟨(nextIdx j).1 / 2, by omega⟩))))
      simp only [hnextj]
      by_cases hpar : m.1 % 2 = 0
      · have hpar' : ¬ (nextIdx m).1 % 2 = 0 := by split_ifs at hmod <;> omega
        simp only [dite_eq_left hpar, dite_eq_right hpar', Equiv.symm_apply_apply,
          collarDstRaw, collarSrcRaw]
        congr 3; split_ifs at hmod <;> omega
      · have hpar' : (nextIdx m).1 % 2 = 0 := by split_ifs at hmod <;> omega
        simp only [dite_eq_right hpar, dite_eq_left hpar', Equiv.symm_apply_apply,
          collarDstRaw, collarSrcRaw]
        congr 3; ext; rw [nextIdx_val]; dsimp only; split_ifs at hmod with hlt
        · have heq : (m.1 + 1) / 2 = m.1 / 2 + 1 := by omega
          rw [hmod, heq, Nat.mod_eq_of_lt (by omega)]
        · have heq2 : m.1 / 2 + 1 = n := by omega
          simp only [hmod, heq2, Nat.mod_self]
    · simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]; intro j
      rw [getElem_of_eq_ofFn (rfl : collarBdry1 n = collarBdry1 n),
        getElem_of_eq_ofFn (rfl : collarBdry1 n = collarBdry1 n)]
      simp only [Equiv.symm_apply_apply, collarDstRaw, collarSrcRaw]
      have hidx : (⟨(nextIdx j).1, by
          have h1 : (collarBdry1 n).length = n := by dsimp [collarBdry1]; exact List.length_ofFn
          omega⟩ : Fin n) = nextIdx ⟨j.1, by
          have h1 : (collarBdry1 n).length = n := by dsimp [collarBdry1]; exact List.length_ofFn
          omega⟩ := by
        ext; simp only [nextIdx_val]; congr 1; dsimp [collarBdry1]; exact List.length_ofFn
      rw [hidx, nextIdx_prevIdx, revIdx_nextIdx]
  oriented_edge_count e := by
    rcases hEr : (collarEquivE n).symm e with ⟨b, k₀⟩
    have he : collarEquivE n (b, k₀) = e := ((Equiv.symm_apply_eq (collarEquivE n)).mp hEr).symm
    clear hEr; subst he; rw [Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [collarTri_count, collarBdry0_count, collarBdry1_count]; fin_cases b <;> simp

private noncomputable def collarVert {n : ℕ} (η : IntegralCurve n)
    (u : Fin (Fintype.card (Fin 2 × Fin n))) : E3 :=
  match (collarEquivV n).symm u with | (0, k) => η.vertex k | (1, k) => collarApex η k

/-- Attaching an equilateral-triangle collar on the left of `unionCurves (fun _ : Fin 1 ↦ η) γ`
replaces `η` by `subdivideCurve η` and ensures `bdry 0` is disjoint from `rev` of all boundaries. -/
private theorem attach_collar_left {m n : ℕ} (hn : 1 ≤ n) {L : Fin m → ℕ}
    {γ : ∀ i : Fin m, IntegralCurve (L i)} {η : IntegralCurve n}
    (h : HasOrientableDome (m := 1 + m)
      (L := unionLengths (fun _ : Fin 1 ↦ n) L) (unionCurves (fun _ : Fin 1 ↦ η) γ)) :
    ∃ (S : OrientedGraphSurface (m + 1)) (v : Fin S.numVerts → E3),
      (∀ e : Fin S.numEdges, dist (v (S.src e)) (v (S.dst e)) = 1) ∧
      (∃ (hlen : (S.bdry 0).length = n + n) (rev : Bool),
        ∀ j : Fin (n + n), v (S.src ((S.bdry 0)[hlen.symm ▸ j])) =
          (if rev then (subdivideCurve η).reverse else subdivideCurve η).vertex j) ∧
      (∀ e ∈ S.bdry 0, S.rev e ∉ S.bdry 0) ∧
      (∀ (i : Fin m) (e : Fin S.numEdges), e ∈ S.bdry i.succ → S.rev e ∉ S.bdry 0) ∧
      (∀ i : Fin m, ∃ (hlen : (S.bdry i.succ).length = L i) (rev : Bool),
        ∀ j : Fin (L i), v (S.src ((S.bdry i.succ)[hlen.symm ▸ j])) =
          (if rev then (γ i).reverse else γ i).vertex j) := by
  have hc0_simple : ∀ e ∈ (collarSurface n hn).bdry 0,
      (collarSurface n hn).rev e ∉ (collarSurface n hn).bdry 0 := by
    intro e he hrev; dsimp only [collarSurface, collarBdry0, collarRev] at he hrev
    obtain ⟨m₁, rfl⟩ := List.mem_ofFn.mp he; obtain ⟨m₂, hm₂⟩ := List.mem_ofFn.mp hrev
    split_ifs at hm₂ <;> simp [collarRevRaw, (collarEquivE n).injective.eq_iff] at hm₂
  have hc1_simple : ∀ e ∈ (collarSurface n hn).bdry (Fin.last 1),
      (collarSurface n hn).rev e ∉ (collarSurface n hn).bdry (Fin.last 1) := by
    intro e he hrev; dsimp only [collarSurface, collarBdry1, collarRev] at he hrev
    obtain ⟨k₁, rfl⟩ := List.mem_ofFn.mp he; obtain ⟨k₂, hk₂⟩ := List.mem_ofFn.mp hrev
    simp [collarRevRaw, (collarEquivE n).injective.eq_iff] at hk₂
  have hlen0 : ((collarSurface n hn).bdry 0).length = n + n := by
    dsimp [collarSurface, collarBdry0]; exact List.length_ofFn
  have hlen1 : ((collarSurface n hn).bdry (Fin.last 1)).length = n := by
    dsimp [collarSurface, collarBdry1]; exact List.length_ofFn
  obtain ⟨S', v', hunit', hb', hsim', hdisj'⟩ := glue_with_collar (m₁ := 1) (m₂ := m) (n := n)
    (L₁ := fun _ : Fin 1 ↦ n + n) (L₂ := L)
    (γ₁ := fun _ : Fin 1 ↦ subdivideCurve η) (γ₂ := γ) (η := η)
    (collarSurface n hn) (collarVert η)
    (fun e ↦ by
      dsimp only [collarSurface, collarVert]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases (collarEquivE n).symm e with ⟨b, k⟩; fin_cases b
      · exact collarApex_left η k
      · exact collarApex_right η k
      · rw [dist_comm]; exact η.unit_edge k
      · rw [dist_comm]; exact collarApex_left η k
      · rw [dist_comm]; exact collarApex_right η k
      · exact η.unit_edge k)
    ⟨hlen1, fun j ↦ by
      simp only [IntegralCurve.reverse_vertex]
      rw [getElem_of_eq_ofFn (rfl : (collarSurface n hn).bdry (Fin.last 1) = collarBdry1 n)]
      dsimp only [collarSurface, collarBdry1, collarVert]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; dsimp only [collarSrcRaw]
      rw [nextIdx_prevIdx]; congr 2; exact Fin.ext (fin_cast_val hlen1.symm j)⟩
    hc1_simple
    (fun i₁ x hx hrev ↦ by
      fin_cases i₁; dsimp only [collarSurface, collarBdry0, collarBdry1, collarRev] at hx hrev
      obtain ⟨m₀, rfl⟩ := List.mem_ofFn.mp hx; obtain ⟨k₀, hk₀⟩ := List.mem_ofFn.mp hrev
      split_ifs at hk₀ <;> simp [collarRevRaw, (collarEquivE n).injective.eq_iff] at hk₀)
    (fun i ↦ by
      fin_cases i
      refine ⟨hlen0, false, fun j ↦ ?_⟩
      change collarVert η ((collarSurface n hn).src ((collarSurface n hn).bdry 0)[hlen0.symm ▸ j]) =
        (if false then (subdivideCurve η).reverse else subdivideCurve η).vertex j
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [getElem_of_eq_ofFn (rfl : (collarSurface n hn).bdry 0 = collarBdry0 n)]
      have hjv : (hlen0.symm ▸ j :
          Fin ((collarSurface n hn).bdry 0).length).1 = j.1 := fin_cast_val _ _
      simp only [hjv]
      dsimp only [collarSurface, collarBdry0, collarVert, subdivideCurve]
      split_ifs with hpar <;> simp only [Equiv.symm_apply_apply, collarSrcRaw])
    h
  let eRe : Fin (m + 1) ≃ Fin (1 + m) := finCongr (Nat.add_comm m 1)
  have hidxRe : ∀ i : Fin m, eRe i.succ = Fin.natAdd 1 i := fun i ↦ Fin.ext (by simp [eRe]; omega)
  let S : OrientedGraphSurface (m + 1) :=
    { S' with
      bdry := fun i ↦ S'.bdry (eRe i), bdry_nonempty := fun i ↦ S'.bdry_nonempty (eRe i)
      bdry_closed := fun i ↦ S'.bdry_closed (eRe i)
      oriented_edge_count := fun e ↦ by
        rw [Fintype.sum_equiv eRe (fun i ↦ ((S'.bdry (eRe i)).map S'.rev).count e)
          (fun i ↦ ((S'.bdry i).map S'.rev).count e) (fun _ ↦ rfl)]
        exact S'.oriented_edge_count e }
  refine ⟨S, v', hunit', ?_, hsim' 0 hc0_simple, ?_, fun i ↦ ?_⟩
  · obtain ⟨hlen, rev, hv⟩ := hb' 0
    have hL0 := unionLengths_left (fun _ : Fin 1 ↦ n + n) L 0 Nat.zero_lt_one
    exact ⟨hlen.trans hL0, rev, bdry_reindex_vertex S v' 0 hL0
      (unionCurves_vertex_left (fun _ : Fin 1 ↦ subdivideCurve η) γ 0 Nat.zero_lt_one)
      hlen rev hv⟩
  · intro i e he
    exact hdisj' rfl (Fin.natAdd 1 i) 0 e (by simp [Fin.ext_iff]) (by rw [← hidxRe i]; exact he)
  · obtain ⟨hlen, rev, hv⟩ := hb' (Fin.natAdd 1 i)
    have hidx : (⟨(Fin.natAdd 1 i).1 - 1, by simp⟩ : Fin m) = i := Fin.ext (by simp)
    have hLi : unionLengths (fun _ : Fin 1 ↦ n + n) L (Fin.natAdd 1 i) = L i := by
      rw [unionLengths_right (fun _ : Fin 1 ↦ n + n) L (Fin.natAdd 1 i) (by simp), hidx]
    exact bdry_reindex_eq S' v' (hidxRe i) ⟨hlen.trans hLi, rev,
      bdry_reindex_vertex S' v' (Fin.natAdd 1 i) hLi (fun k ↦ by
        rw [unionCurves_vertex_right (fun _ : Fin 1 ↦ subdivideCurve η) γ (Fin.natAdd 1 i)
          (by simp) k]
        exact curve_vertex_eq_of_idx γ hidx _ _ (by simp [fin_cast_val])) hlen rev hv⟩

private theorem dome_rev_right {m n : ℕ} {L : Fin m → ℕ}
    {γ : ∀ i : Fin m, IntegralCurve (L i)} {η : IntegralCurve n}
    (h : HasOrientableDome (m := m + 1)
      (L := unionLengths L (fun _ : Fin 1 ↦ n)) (unionCurves γ (fun _ : Fin 1 ↦ η))) :
    HasOrientableDome (m := 1 + m)
      (L := unionLengths (fun _ : Fin 1 ↦ n) (fun i : Fin m ↦ L i.rev))
      (unionCurves (fun _ : Fin 1 ↦ η) (fun i : Fin m ↦ γ i.rev)) := by
  let eR := (finCongr (Nat.add_comm m 1)).trans Fin.revPerm
  have heLast : eR (Fin.last m) = 0 := Fin.ext (by simp [eR]; omega)
  refine HasOrientableDome.of_equiv eR (fun i ↦ ?_) (fun i j ↦ ?_) h
  · by_cases hlast : i = Fin.last m
    · subst hlast; rw [unionLengths_right _ _ (Fin.last m) (by simp), heLast,
        unionLengths_left _ _ 0 Nat.zero_lt_one]
    · let k : Fin m :=
        ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hlast (Fin.ext h))⟩
      have hk := k.2
      have hgt : ¬ (eR k.castSucc).1 < 1 := by simp [eR, Fin.val_rev]; omega
      change unionLengths L (fun _ : Fin 1 ↦ n) k.castSucc =
        unionLengths (fun _ : Fin 1 ↦ n) (fun r : Fin m ↦ L r.rev) (eR k.castSucc)
      rw [unionLengths_left _ _ k.castSucc k.2, unionLengths_right _ _ (eR k.castSucc) hgt]
      congr 1; ext; simp [eR, Fin.val_rev]; omega
  · by_cases hlast : i = Fin.last m
    · subst hlast
      have hL := (unionLengths_right L (fun _ : Fin 1 ↦ n) (Fin.last m) (by simp)).trans
        (unionLengths_left (fun _ : Fin 1 ↦ n) (fun i : Fin m ↦ L i.rev) 0
          Nat.zero_lt_one).symm
      have hs := curve_vertex_eq_of_idx_cast
        (unionCurves (fun _ : Fin 1 ↦ η) (fun i : Fin m ↦ γ i.rev)) heLast
        (by rw [heLast]; exact hL) hL j
      rw [unionCurves_vertex_right _ _ (Fin.last m) (by simp)]
      rw [unionCurves_vertex_left _ _ 0 Nat.zero_lt_one] at hs
      exact (congrArg η.vertex (Fin.ext (by simp [fin_cast_val]))).trans hs.symm
    · let k : Fin m :=
        ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hlast (Fin.ext h))⟩
      have hik : i = k.castSucc := rfl
      have hgt : ¬ (eR k.castSucc).1 < 1 := by simp [eR, Fin.val_rev]; omega
      have hidx : k = (⟨(eR k.castSucc).1 - 1, by omega⟩ : Fin m).rev := by
        ext; simp [eR, Fin.val_rev]; omega
      have hL2 : unionLengths L (fun _ : Fin 1 ↦ n) i =
          unionLengths (fun _ : Fin 1 ↦ n) (fun r : Fin m ↦ L r.rev) (eR i) := by
        rw [hik, unionLengths_left _ _ k.castSucc k.2, unionLengths_right _ _ (eR k.castSucc) hgt]
        congr 1
      have hs1 := curve_vertex_eq_of_idx_cast
        (unionCurves γ (fun _ : Fin 1 ↦ η)) hik rfl (by rw [hik]) j
      have hs2 := curve_vertex_eq_of_idx_cast
        (unionCurves (fun _ : Fin 1 ↦ η) (fun r : Fin m ↦ γ r.rev))
        (congrArg eR hik) hL2 (by rw [← congrArg eR hik]; exact hL2) j
      rw [unionCurves_vertex_left _ _ k.castSucc k.2] at hs1
      rw [unionCurves_vertex_right _ _ (eR k.castSucc) hgt] at hs2
      exact hs1.trans ((curve_vertex_eq_of_idx γ hidx _ _ (by simp [fin_cast_val])).trans hs2.symm)

private theorem glue_right_family {m₁ m₂ n : ℕ} (hn : 1 ≤ n)
    {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    {η : IntegralCurve n}
    (h₁ : HasOrientableDome (m := m₁ + 1)
      (L := unionLengths L₁ (fun _ : Fin 1 ↦ n)) (unionCurves γ₁ (fun _ : Fin 1 ↦ η)))
    (h₂ : HasOrientableDome (m := m₂ + 1)
      (L := fun i ↦ match i with | ⟨0, _⟩ => n | ⟨j + 1, _⟩ => L₂ ⟨j, by omega⟩)
      (fun i ↦ match i with | ⟨0, _⟩ => η | ⟨j + 1, _⟩ => γ₂ ⟨j, by omega⟩)) :
    HasOrientableDome (unionCurves γ₁ γ₂) := by
  let eIn : Fin (m₂ + 1) ≃ Fin (1 + m₂) := finCongr (by omega)
  have h₂_cons : HasOrientableDome (m := 1 + m₂)
      (L := unionLengths (fun _ : Fin 1 ↦ n) L₂) (unionCurves (fun _ : Fin 1 ↦ η) γ₂) := by
    refine HasOrientableDome.of_equiv eIn (fun i ↦ ?_) (fun i j ↦ ?_) h₂
    · rcases i with ⟨_ | m, hm⟩; · rfl
      · rw [unionLengths_right _ _ (eIn ⟨m + 1, hm⟩) (by simp [eIn])]; dsimp only; congr 1
    · rcases i with ⟨_ | m, hm⟩
      · rw [unionCurves_vertex_left _ _ (eIn ⟨0, hm⟩) (Nat.zero_lt_one)]
      · rw [unionCurves_vertex_right _ _ (eIn ⟨m + 1, hm⟩) (by simp [eIn])]
        exact congrArg (γ₂ ⟨m, by omega⟩).vertex (Fin.ext (by simp [fin_cast_val]))
  obtain ⟨S₂, v₂, hunit₂, hb₂₀, hsimple₂, hdisj₂, hbdry₂_rest⟩ := attach_collar_left hn h₂_cons
  let S₂_rev : OrientedGraphSurface (m₂ + 1) :=
    { S₂ with
      bdry := fun i ↦ S₂.bdry i.rev, bdry_nonempty := fun i ↦ S₂.bdry_nonempty i.rev
      bdry_closed := fun i ↦ S₂.bdry_closed i.rev
      oriented_edge_count := fun e ↦ by
        rw [Fintype.sum_equiv Fin.revPerm (fun i ↦ ((S₂.bdry i.rev).map S₂.rev).count e)
          (fun i ↦ ((S₂.bdry i).map S₂.rev).count e) (fun _ ↦ rfl)]
        exact S₂.oriented_edge_count e }
  have hlast₂ : (Fin.last m₂).rev = (0 : Fin (m₂ + 1)) := by ext; simp
  have hcast₂ : ∀ i : Fin m₂, i.castSucc.rev = i.rev.succ :=
    fun i ↦ by ext; simp [Fin.rev_castSucc]
  obtain ⟨hlen₂', rev₂, hv₂'⟩ := bdry_reindex_eq S₂ v₂ (γ := subdivideCurve η) hlast₂ hb₂₀
  have hrest₂' : ∀ i : Fin m₂, ∃ (hlen : (S₂_rev.bdry i.castSucc).length = L₂ i.rev) (rev : Bool),
      ∀ j : Fin (L₂ i.rev), v₂ (S₂_rev.src ((S₂_rev.bdry i.castSucc)[hlen.symm ▸ j])) =
        (if rev then (γ₂ i.rev).reverse else γ₂ i.rev).vertex j :=
    fun i ↦ bdry_reindex_eq S₂ v₂ (γ := γ₂ i.rev) (hcast₂ i) (hbdry₂_rest i.rev)
  have hsim₂' : ∀ e ∈ S₂_rev.bdry (Fin.last m₂), S₂_rev.rev e ∉ S₂_rev.bdry (Fin.last m₂) :=
    fun e he hrev ↦ hsimple₂ e (hlast₂ ▸ he) (hlast₂ ▸ hrev)
  have hdisj₂' : ∀ (i₂ : Fin m₂) (x : Fin S₂_rev.numEdges),
      x ∈ S₂_rev.bdry i₂.castSucc → S₂_rev.rev x ∉ S₂_rev.bdry (Fin.last m₂) := by
    intro i₂ x hx hrev; dsimp only [S₂_rev] at hx hrev
    rw [hcast₂ i₂] at hx; rw [hlast₂] at hrev; exact hdisj₂ i₂.rev x hx hrev
  obtain ⟨S₁, v₁, hunit₁, hb₁₀, _, _, hbdry₁_rest⟩ := attach_collar_left hn (dome_rev_right h₁)
  let eS₁ : Fin (m₁ + 1) ≃ Fin (1 + m₁) := finCongr (Nat.add_comm m₁ 1)
  let S₁' : OrientedGraphSurface (1 + m₁) :=
    { S₁ with
      bdry := fun i ↦ S₁.bdry (eS₁.symm i),
      bdry_nonempty := fun i ↦ S₁.bdry_nonempty (eS₁.symm i),
      bdry_closed := fun i ↦ S₁.bdry_closed (eS₁.symm i),
      oriented_edge_count := fun e ↦ by
        rw [Fintype.sum_equiv eS₁.symm (fun i ↦ ((S₁.bdry (eS₁.symm i)).map S₁.rev).count e)
          (fun i ↦ ((S₁.bdry i).map S₁.rev).count e) (fun _ ↦ rfl)]
        exact S₁.oriented_edge_count e }
  have h₁_cons : HasOrientableDome (m := 1 + m₁)
      (L := unionLengths (fun _ : Fin 1 ↦ n + n) (fun i : Fin m₁ ↦ L₁ i.rev))
      (unionCurves (fun _ : Fin 1 ↦ subdivideCurve η) (fun i : Fin m₁ ↦ γ₁ i.rev)) := by
    refine ⟨S₁', v₁, hunit₁, fun i ↦ ?_⟩
    rcases i with ⟨_ | k, hk⟩
    · have h0eq : eS₁.symm ⟨0, hk⟩ = 0 := Fin.ext rfl
      obtain ⟨hlen, rev, hv⟩ := bdry_reindex_eq S₁ v₁ h0eq hb₁₀
      have hL0 := unionLengths_left (fun _ : Fin 1 ↦ n + n) (fun i : Fin m₁ ↦ L₁ i.rev) 0
        Nat.zero_lt_one
      exact ⟨hlen.trans hL0, rev, bdry_reindex_vertex S₁' v₁ 0 hL0
        (unionCurves_vertex_left (fun _ : Fin 1 ↦ subdivideCurve η)
          (fun i : Fin m₁ ↦ γ₁ i.rev) 0 Nat.zero_lt_one)
        hlen rev hv⟩
    · have hkeq : eS₁.symm ⟨k + 1, hk⟩ = (⟨k, by omega⟩ : Fin m₁).succ := Fin.ext rfl
      obtain ⟨hlen, rev, hv⟩ := bdry_reindex_eq S₁ v₁ hkeq (hbdry₁_rest ⟨k, by omega⟩)
      have hL := unionLengths_right (fun _ : Fin 1 ↦ n + n) (fun i : Fin m₁ ↦ L₁ i.rev)
        ⟨k + 1, hk⟩ (by simp)
      refine ⟨hlen.trans hL, rev, bdry_reindex_vertex S₁' v₁ ⟨k + 1, hk⟩ hL (fun j ↦ ?_)
        hlen rev hv⟩
      rw [unionCurves_vertex_right (fun _ : Fin 1 ↦ subdivideCurve η)
        (fun i : Fin m₁ ↦ γ₁ i.rev) ⟨k + 1, hk⟩ (by simp)]
      exact congrArg (γ₁ (⟨k, by omega⟩ : Fin m₁).rev).vertex (Fin.ext (by simp))
  have hglued_rev : HasOrientableDome
      (unionCurves (fun i : Fin m₂ ↦ γ₂ i.rev) (fun i : Fin m₁ ↦ γ₁ i.rev)) := by
    cases rev₂
    · have hlen₂_f : ((flipOrientation S₂_rev).bdry (Fin.last m₂)).length = n + n := by
        dsimp only [S₂_rev]; simpa [flipOrientation, flipBdry] using hlen₂'
      obtain ⟨S, v, hu, hb, _⟩ := glue_with_collar (m₁ := m₂) (m₂ := m₁) (n := n + n)
        (flipOrientation S₂_rev) v₂ hunit₂
        ⟨hlen₂_f, fun j ↦ by
          simpa using flipBdry_vertex_eq S₂_rev v₂ (Fin.last m₂) hlen₂' false hv₂' j⟩
        (flipBdry_simple S₂_rev (Fin.last m₂) hsim₂')
        (fun i₂ x hx hrev ↦ by
          dsimp only [flipOrientation, flipBdry] at hx hrev
          obtain ⟨k₁, rfl⟩ := List.mem_ofFn.mp hx; obtain ⟨k₂, hk₂⟩ := List.mem_ofFn.mp hrev
          have hidx_eq : S₂_rev.rev (S₂_rev.bdry i₂.castSucc)[prevIdx (revIdx k₁)] =
              (S₂_rev.bdry (Fin.last m₂))[prevIdx (revIdx k₂)] := by
            have h1 := congrArg S₂_rev.rev hk₂; simpa only [S₂_rev.rev_rev] using h1.symm
          exact hdisj₂' i₂ _ (List.getElem_mem _) (hidx_eq ▸ List.getElem_mem _))
        (fun i₂ ↦ by
          obtain ⟨hlen, rev, hv⟩ := hrest₂' i₂
          exact ⟨by simp [flipOrientation, flipBdry, hlen], !rev,
            fun j ↦ flipBdry_vertex_eq S₂_rev v₂ i₂.castSucc hlen rev hv j⟩) h₁_cons
      exact ⟨S, v, hu, hb⟩
    · obtain ⟨S, v, hu, hb, _⟩ := glue_with_collar (m₁ := m₂) (m₂ := m₁) (n := n + n)
        S₂_rev v₂ hunit₂ ⟨hlen₂', fun j ↦ by dsimp only [S₂_rev]; simpa using hv₂' j⟩
        hsim₂' hdisj₂' hrest₂' h₁_cons
      exact ⟨S, v, hu, hb⟩
  let eBack : Fin (m₂ + m₁) ≃ Fin (m₁ + m₂) := (finCongr (Nat.add_comm m₂ m₁)).trans Fin.revPerm
  refine HasOrientableDome.of_equiv eBack (fun i ↦ ?_) (fun i j ↦ ?_) hglued_rev
  · by_cases hi : i.1 < m₂
    · have hgt : ¬ (eBack i).1 < m₁ := by simp [eBack, Fin.val_rev]; omega
      rw [unionLengths_left _ _ i hi, unionLengths_right _ _ (eBack i) hgt]
      congr 1; ext; simp [eBack, Fin.val_rev]; omega
    · have hlt : (eBack i).1 < m₁ := by simp [eBack, Fin.val_rev]; omega
      rw [unionLengths_right _ _ i hi, unionLengths_left _ _ (eBack i) hlt]
      congr 1; ext; simp [eBack, Fin.val_rev]; omega
  · by_cases hi : i.1 < m₂
    · have hgt : ¬ (eBack i).1 < m₁ := by simp [eBack, Fin.val_rev]; omega
      rw [unionCurves_vertex_left _ _ i hi, unionCurves_vertex_right _ _ (eBack i) hgt]
      exact curve_vertex_eq_of_idx γ₂ (Fin.ext (by simp [eBack, Fin.val_rev]; omega)) _ _
        (by simp [fin_cast_val])
    · have hlt : (eBack i).1 < m₁ := by simp [eBack, Fin.val_rev]; omega
      rw [unionCurves_vertex_right _ _ i hi, unionCurves_vertex_left _ _ (eBack i) hlt]
      exact curve_vertex_eq_of_idx γ₁ (Fin.ext (by simp [eBack, Fin.val_rev]; omega)) _ _
        (by simp [fin_cast_val])

/-- Gluing two orientable domes along a shared boundary curve `η`, provided the boundary list on
the second surface contains no pair of opposite edges. -/
theorem HasOrientableDome.glue {m₁ m₂ n : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    {η : IntegralCurve n}
    (h₁ : HasOrientableDome (m := m₁ + 1)
      (L := unionLengths L₁ (fun _ : Fin 1 ↦ n)) (unionCurves γ₁ (fun _ : Fin 1 ↦ η)))
    (S₂ : OrientedGraphSurface (m₂ + 1)) (v₂ : Fin S₂.numVerts → E3)
    (hunit₂ : ∀ e : Fin S₂.numEdges, dist (v₂ (S₂.src e)) (v₂ (S₂.dst e)) = 1)
    (hbdry₂₀ : ∃ (hlen : (S₂.bdry 0).length = n) (rev : Bool),
      ∀ j : Fin n, v₂ (S₂.src ((S₂.bdry 0)[hlen.symm ▸ j])) =
        (if rev then η.reverse else η).vertex j)
    (_hsimple₂ : ∀ e ∈ S₂.bdry 0, S₂.rev e ∉ S₂.bdry 0)
    (hbdry₂_rest : ∀ i : Fin m₂, ∃ (hlen : (S₂.bdry i.succ).length = L₂ i) (rev : Bool),
      ∀ j : Fin (L₂ i), v₂ (S₂.src ((S₂.bdry i.succ)[hlen.symm ▸ j])) =
        (if rev then (γ₂ i).reverse else γ₂ i).vertex j) :
    HasOrientableDome (unionCurves γ₁ γ₂) := by
  obtain ⟨hlen₀, rev₀, hv₀⟩ := hbdry₂₀
  have hn : 1 ≤ n := hlen₀ ▸ List.length_pos_iff.mpr (S₂.bdry_nonempty 0)
  refine glue_right_family hn h₁ ⟨S₂, v₂, hunit₂, fun i ↦ ?_⟩
  rcases i with ⟨_ | k, hk⟩; · exact ⟨hlen₀, rev₀, hv₀⟩
  · exact hbdry₂_rest ⟨k, by omega⟩

/-- Gluing two orientable domes along a shared boundary curve `η` without extra boundary
simplicity assumptions (handled automatically by subdividing collars). -/
theorem HasOrientableDome.glueRightFamily {m₁ m₂ n : ℕ} (hn : 1 ≤ n)
    {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    {η : IntegralCurve n}
    (h₁ : HasOrientableDome (m := m₁ + 1)
      (L := unionLengths L₁ (fun _ : Fin 1 ↦ n)) (unionCurves γ₁ (fun _ : Fin 1 ↦ η)))
    (h₂ : HasOrientableDome (m := m₂ + 1)
      (L := fun i ↦ match i with | ⟨0, _⟩ => n | ⟨j + 1, _⟩ => L₂ ⟨j, by omega⟩)
      (fun i ↦ match i with | ⟨0, _⟩ => η | ⟨j + 1, _⟩ => γ₂ ⟨j, by omega⟩)) :
    HasOrientableDome (unionCurves γ₁ γ₂) :=
  glue_right_family hn h₁ h₂

private def moveSecondToLastEquiv (k : ℕ) : Fin (k + 2) ≃ Fin ((k + 1) + 1) where
  toFun i := if h0 : i.1 = 0 then ⟨0, by omega⟩ else if h1 : i.1 = 1 then ⟨k + 1, by omega⟩
    else ⟨i.1 - 1, by have := i.2; omega⟩
  invFun i := if h0 : i.1 = 0 then ⟨0, by omega⟩ else if h1 : i.1 = k + 1 then ⟨1, by omega⟩
    else ⟨i.1 + 1, by have := i.2; omega⟩
  left_inv i := by
    have hi : i.1 < k + 2 := i.2
    ext; dsimp only; simp only [apply_dite Fin.val]; split_ifs <;> first | contradiction | omega
  right_inv i := by
    have hi : i.1 < (k + 1) + 1 := i.2
    ext; dsimp only; simp only [apply_dite Fin.val]; split_ifs <;> first | contradiction | omega

private theorem moveSecondToLast_dome {n₁ n₂ k : ℕ} {γ₁ : IntegralCurve n₁} {γ₂ : IntegralCurve n₂}
    {ρ : Fin k → UnitRhombus}
    (h : HasOrientableDome (m := k + 2)
      (L := fun i ↦ match i with | ⟨0, _⟩ => n₁ | ⟨1, _⟩ => n₂ | ⟨_ + 2, _⟩ => 4)
      (fun i ↦ match i with | ⟨0, _⟩ => γ₁ | ⟨1, _⟩ => γ₂ | ⟨j + 2, _⟩ => ρ ⟨j, by omega⟩)) :
    HasOrientableDome (m := (k + 1) + 1)
      (L := unionLengths (fun i : Fin (k + 1) ↦ match i with | ⟨0, _⟩ => n₁ | ⟨_ + 1, _⟩ => 4)
        (fun _ : Fin 1 ↦ n₂))
      (unionCurves (fun i : Fin (k + 1) ↦ match i with
        | ⟨0, _⟩ => γ₁ | ⟨j + 1, _⟩ => ρ ⟨j, by omega⟩) (fun _ : Fin 1 ↦ γ₂)) := by
  let L₁_R : Fin (k + 1) → ℕ := fun i ↦ match i with | ⟨0, _⟩ => n₁ | ⟨_ + 1, _⟩ => 4
  let L_R := unionLengths L₁_R (fun _ : Fin 1 ↦ n₂)
  let C_R : ∀ i : Fin ((k + 1) + 1), IntegralCurve (L_R i) :=
    unionCurves (fun i : Fin (k + 1) ↦ match i with
      | ⟨0, _⟩ => γ₁ | ⟨j + 1, _⟩ => ρ ⟨j, by omega⟩) (fun _ : Fin 1 ↦ γ₂)
  have he0 : ∀ hm : 0 < k + 2, moveSecondToLastEquiv k ⟨0, hm⟩ = ⟨0, Nat.zero_lt_succ (k + 1)⟩ :=
    fun _ ↦ Fin.ext (by simp [moveSecondToLastEquiv])
  have he1 : ∀ hm : 1 < k + 2, moveSecondToLastEquiv k ⟨1, hm⟩ = ⟨k + 1, by omega⟩ :=
    fun _ ↦ Fin.ext (by simp [moveSecondToLastEquiv])
  have he2 : ∀ (m : ℕ) (hm : m + 2 < k + 2),
      moveSecondToLastEquiv k ⟨m + 2, hm⟩ = ⟨m + 1, by omega⟩ :=
    fun _ _ ↦ Fin.ext (by simp [moveSecondToLastEquiv])
  refine HasOrientableDome.of_equiv (moveSecondToLastEquiv k) (fun i ↦ ?_) (fun i j ↦ ?_) h
  · rcases i with ⟨_ | _ | m, hm⟩; · rfl
    · rw [he1 hm, unionLengths_right L₁_R (fun _ : Fin 1 ↦ n₂) ⟨k + 1, by omega⟩ (by simp)]
    · rw [he2 m hm, unionLengths_left L₁_R (fun _ : Fin 1 ↦ n₂) ⟨m + 1, by omega⟩ (by simp; omega)]
  · rcases i with ⟨_ | _ | m, hm⟩
    · have hL0' : n₁ = L_R ⟨0, Nat.zero_lt_succ (k + 1)⟩ :=
        (unionLengths_left L₁_R (fun _ : Fin 1 ↦ n₂) ⟨0, _⟩ (Nat.zero_lt_succ k)).symm
      have hs := curve_vertex_eq_of_idx_cast C_R (he0 hm) (by rw [he0 hm]; exact hL0') hL0' j
      rw [unionCurves_vertex_left _ _ ⟨0, Nat.zero_lt_succ (k + 1)⟩ (Nat.zero_lt_succ k)] at hs
      exact (congrArg γ₁.vertex (Fin.ext (by simp only [fin_cast_val]))).trans hs.symm
    · have hL1' : n₂ = L_R ⟨k + 1, by omega⟩ :=
        (unionLengths_right L₁_R (fun _ : Fin 1 ↦ n₂) ⟨k + 1, by omega⟩ (by simp)).symm
      have hs := curve_vertex_eq_of_idx_cast C_R (he1 hm) (by rw [he1 hm]; exact hL1') hL1' j
      rw [unionCurves_vertex_right _ _ ⟨k + 1, by omega⟩ (by simp)] at hs
      exact (congrArg γ₂.vertex (Fin.ext (by simp only [fin_cast_val]))).trans hs.symm
    · have hL2' : 4 = L_R ⟨m + 1, by omega⟩ :=
        (unionLengths_left L₁_R (fun _ : Fin 1 ↦ n₂) ⟨m + 1, by omega⟩ (by simp; omega)).symm
      have hs := curve_vertex_eq_of_idx_cast C_R (he2 m hm) (by rw [he2 m hm]; exact hL2') hL2' j
      rw [unionCurves_vertex_left _ _ ⟨m + 1, by omega⟩ (by simp; omega)] at hs
      exact (congrArg (ρ ⟨m, by omega⟩).vertex
        (Fin.ext (by simp only [fin_cast_val]))).trans hs.symm

private def transPermEquiv (k₁ k₂ : ℕ) : Fin ((k₁ + 1) + (k₂ + 1)) ≃ Fin ((k₁ + k₂) + 2) where
  toFun i := if h0 : i.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
    else if hlt : i.1 < k₁ + 1 then ⟨i.1 + 1, by omega⟩
    else if heq : i.1 = k₁ + 1 then ⟨1, Nat.one_lt_succ_succ _⟩
    else ⟨i.1, by have := i.2; omega⟩
  invFun i := if h0 : i.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
    else if h1 : i.1 = 1 then ⟨k₁ + 1, by omega⟩
    else if hlt : i.1 < k₁ + 2 then ⟨i.1 - 1, by have := i.2; omega⟩
    else ⟨i.1, by have := i.2; omega⟩
  left_inv i := by
    have hi : i.1 < (k₁ + 1) + (k₂ + 1) := i.2
    ext; dsimp only; simp only [apply_dite Fin.val]; split_ifs <;> first | contradiction | omega
  right_inv i := by
    have hi : i.1 < (k₁ + k₂) + 2 := i.2
    ext; dsimp only; simp only [apply_dite Fin.val]; split_ifs <;> first | contradiction | omega

private theorem transPermEquiv_zero {k₁ k₂ : ℕ} (h0 : 0 < (k₁ + 1) + (k₂ + 1)) :
    transPermEquiv k₁ k₂ ⟨0, h0⟩ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [transPermEquiv])
private theorem transPermEquiv_lt {k₁ k₂ m : ℕ} (hm : m + 1 < k₁ + 1)
    (hm' : m + 1 < (k₁ + 1) + (k₂ + 1)) : transPermEquiv k₁ k₂ ⟨m + 1, hm'⟩ = ⟨m + 2, by omega⟩ :=
  Fin.ext (by
    simp only [transPermEquiv, Equiv.coe_fn_mk, apply_dite Fin.val]
    split_ifs <;> first | contradiction | omega)
private theorem transPermEquiv_eq {k₁ k₂ : ℕ} (x : Fin ((k₁ + 1) + (k₂ + 1))) (hx : x.1 = k₁ + 1) :
    transPermEquiv k₁ k₂ x = ⟨1, Nat.one_lt_succ_succ _⟩ :=
  Fin.ext (by
    simp only [transPermEquiv, Equiv.coe_fn_mk, apply_dite Fin.val]
    split_ifs <;> omega)
private theorem transPermEquiv_gt {k₁ k₂ : ℕ} (x : Fin ((k₁ + 1) + (k₂ + 1)))
    (hlt : ¬ x.1 < k₁ + 1) (hne : x.1 ≠ k₁ + 1) :
    transPermEquiv k₁ k₂ x = ⟨x.1, by have := x.2; omega⟩ :=
  Fin.ext (by
    simp only [transPermEquiv, Equiv.coe_fn_mk, apply_dite Fin.val]
    split_ifs <;> omega)

private def appendRhombus {k₁ k₂ : ℕ} (ρ₁ : Fin k₁ → UnitRhombus) (ρ₂ : Fin k₂ → UnitRhombus)
    (j : Fin (k₁ + k₂)) : UnitRhombus := Fin.append ρ₁ ρ₂ j
private def transRightL (n₃ k₂ : ℕ) : Fin (k₂ + 1) → ℕ | ⟨0, _⟩ => n₃ | ⟨_ + 1, _⟩ => 4
private def transRightC {n₃ k₂ : ℕ} (γ₃ : IntegralCurve n₃) (ρ₂ : Fin k₂ → UnitRhombus) :
    ∀ i : Fin (k₂ + 1), IntegralCurve (transRightL n₃ k₂ i)
  | ⟨0, _⟩ => γ₃ | ⟨j + 1, _⟩ => ρ₂ ⟨j, by omega⟩
private def transOutL (n₁ n₃ k₁ k₂ : ℕ) : Fin ((k₁ + k₂) + 2) → ℕ
  | ⟨0, _⟩ => n₁ | ⟨1, _⟩ => n₃ | ⟨_ + 2, _⟩ => 4
private def transOutC {n₁ n₃ k₁ k₂ : ℕ} (γ₁ : IntegralCurve n₁) (γ₃ : IntegralCurve n₃)
    (ρ₁ : Fin k₁ → UnitRhombus) (ρ₂ : Fin k₂ → UnitRhombus) :
    ∀ i : Fin ((k₁ + k₂) + 2), IntegralCurve (transOutL n₁ n₃ k₁ k₂ i)
  | ⟨0, _⟩ => γ₁ | ⟨1, _⟩ => γ₃ | ⟨j + 2, _⟩ => appendRhombus ρ₁ ρ₂ ⟨j, by omega⟩

/-- Transitivity of orientable rhombus equivalence. -/
theorem IsOrientablyRhombusEquiv.trans {n₁ n₂ n₃ : ℕ} (hn₂ : 1 ≤ n₂) {k₁ k₂ : ℕ}
    {γ₁ : IntegralCurve n₁} {γ₂ : IntegralCurve n₂} {γ₃ : IntegralCurve n₃}
    (h₁ : IsOrientablyRhombusEquiv k₁ γ₁ γ₂) (h₂ : IsOrientablyRhombusEquiv k₂ γ₂ γ₃) :
    IsOrientablyRhombusEquiv (k₁ + k₂) γ₁ γ₃ := by
  rcases h₁ with ⟨ρ₁, h₁⟩; rcases h₂ with ⟨ρ₂, h₂⟩
  let L₁ : Fin (k₁ + 1) → ℕ := fun i ↦ match i with | ⟨0, _⟩ => n₁ | ⟨_ + 1, _⟩ => 4
  have hglued := glue_right_family (L₂ := transRightL n₃ k₂) (γ₂ := transRightC γ₃ ρ₂)
    hn₂ (moveSecondToLast_dome h₁)
    (HasOrientableDome.of_equiv (Equiv.refl _) (fun i ↦ by rcases i with ⟨_ | _ | m, hm⟩ <;> rfl)
      (fun i j ↦ by rcases i with ⟨_ | _ | m, hm⟩ <;> exact congrArg _ (Fin.ext (by simp))) h₂)
  have hres : HasOrientableDome (L := transOutL n₁ n₃ k₁ k₂) (transOutC γ₁ γ₃ ρ₁ ρ₂) := by
    refine HasOrientableDome.of_equiv (transPermEquiv k₁ k₂) (fun i ↦ ?_) (fun i j ↦ ?_) hglued
    · by_cases hi : i.1 < k₁ + 1
      · rw [unionLengths_left L₁ (transRightL n₃ k₂) i hi]
        rcases i with ⟨_ | m, hi'⟩; · rw [transPermEquiv_zero hi']; rfl
        · rw [transPermEquiv_lt hi hi']; rfl
      · rw [unionLengths_right L₁ (transRightL n₃ k₂) i hi]; by_cases heq : i.1 = k₁ + 1
        · rw [transPermEquiv_eq i heq,
            (Fin.ext (by dsimp; omega) : (⟨i.1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0)]; rfl
        · rw [transPermEquiv_gt i hi heq,
            (Fin.ext (by dsimp; omega) : (⟨i.1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) =
              ⟨(i.1 - (k₁ + 2)) + 1, by omega⟩),
            (Fin.ext (by dsimp; omega) : (⟨i.1, by omega⟩ : Fin ((k₁ + k₂) + 2)) =
              ⟨(i.1 - 2) + 2, by omega⟩)]; rfl
    · by_cases hi : i.1 < k₁ + 1
      · rw [unionCurves_vertex_left _ _ i hi]; rcases i with ⟨_ | m, hi'⟩
        · have h0 := unionLengths_left L₁ (transRightL n₃ k₂) ⟨0, hi'⟩ (Nat.zero_lt_succ k₁)
          dsimp only [L₁]
          exact curve_vertex_eq_of_idx_cast (transOutC γ₁ γ₃ ρ₁ ρ₂)
            (transPermEquiv_zero hi').symm h0 (h0.trans (by rw [transPermEquiv_zero hi']; rfl)) j
        · have hm : m < k₁ := by dsimp only at hi; omega
          have hL : unionLengths L₁ (transRightL n₃ k₂) ⟨m + 1, hi'⟩ = 4 :=
            unionLengths_left L₁ (transRightL n₃ k₂) ⟨m + 1, hi'⟩ hi
          have hs := curve_vertex_eq_of_idx_cast (transOutC γ₁ γ₃ ρ₁ ρ₂)
            (transPermEquiv_lt hi hi').symm hL
            (hL.trans (by rw [transPermEquiv_lt hi hi']; rfl)) j
          have hLHS : (ρ₁ ⟨m, hm⟩).vertex (hL ▸ j) =
              (transOutC γ₁ γ₃ ρ₁ ρ₂ ⟨m + 2, by omega⟩).vertex (hL ▸ j) := by
            change (ρ₁ ⟨m, hm⟩).vertex (hL ▸ j) = (Fin.append ρ₁ ρ₂ ⟨m, by omega⟩).vertex (hL ▸ j)
            rw [fin_append_castAdd ρ₁ ρ₂ m hm (by omega)]
          exact hLHS.trans hs
      · rw [unionCurves_vertex_right _ _ i hi]
        have hR := unionLengths_right L₁ (transRightL n₃ k₂) i hi
        by_cases heq : i.1 = k₁ + 1
        · have hidx : (⟨i.1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 := Fin.ext (by dsimp; omega)
          have hR0 : unionLengths L₁ (transRightL n₃ k₂) i = n₃ := hR.trans (by rw [hidx]; rfl)
          have h1 := curve_vertex_eq_of_idx_cast (transRightC γ₃ ρ₂) hidx hR hR0 j
          dsimp only [transRightC] at h1
          have h2 := curve_vertex_eq_of_idx_cast (transOutC γ₁ γ₃ ρ₁ ρ₂)
            (transPermEquiv_eq i heq).symm hR0
            (hR0.trans (by rw [transPermEquiv_eq i heq]; rfl)) j
          exact h1.trans h2
        · have hidx : (⟨i.1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) =
              ⟨(i.1 - (k₁ + 2)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hRidx : transPermEquiv k₁ k₂ i = ⟨(i.1 - 2) + 2, by omega⟩ :=
            (transPermEquiv_gt i hi heq).trans (Fin.ext (by dsimp; omega))
          have hR4 : unionLengths L₁ (transRightL n₃ k₂) i = 4 := hR.trans (by rw [hidx]; rfl)
          have h1 := curve_vertex_eq_of_idx_cast (transRightC γ₃ ρ₂) hidx hR hR4 j
          have h2 := curve_vertex_eq_of_idx_cast (transOutC γ₁ γ₃ ρ₁ ρ₂)
            hRidx.symm hR4 (hR4.trans (by rw [hRidx]; rfl)) j
          have hMid : (transRightC γ₃ ρ₂ ⟨(i.1 - (k₁ + 2)) + 1, by omega⟩).vertex (hR4 ▸ j) =
              (transOutC γ₁ γ₃ ρ₁ ρ₂ ⟨(i.1 - 2) + 2, by omega⟩).vertex (hR4 ▸ j) := by
            change (ρ₂ ⟨i.1 - (k₁ + 2), by omega⟩).vertex (hR4 ▸ j) =
              (Fin.append ρ₁ ρ₂ ⟨i.1 - 2, by omega⟩).vertex (hR4 ▸ j)
            rw [fin_append_natAdd ρ₁ ρ₂ (i.1 - 2) (by omega) (by omega)]
            exact congrArg (fun idx ↦ (ρ₂ idx).vertex (hR4 ▸ j)) (Fin.ext (by dsimp; omega))
          exact (h1.trans hMid).trans h2
  exact ⟨Fin.append ρ₁ ρ₂,
    HasOrientableDome.of_equiv (Equiv.refl _) (fun i ↦ by rcases i with ⟨_ | _ | m, hm⟩ <;> rfl)
      (fun i j ↦ by rcases i with ⟨_ | _ | m, hm⟩ <;> exact congrArg _ (Fin.ext (by simp))) hres⟩

private def cobordOutL (n₁ k₁ k₂ : ℕ) : Fin ((k₁ + k₂) + 1) → ℕ | ⟨0, _⟩ => n₁ | ⟨_ + 1, _⟩ => 4
private def cobordOutC {n₁ k₁ k₂ : ℕ} (γ : IntegralCurve n₁)
    (ρ₁ : Fin k₁ → UnitRhombus) (ρ₂ : Fin k₂ → UnitRhombus) :
    ∀ i : Fin ((k₁ + k₂) + 1), IntegralCurve (cobordOutL n₁ k₁ k₂ i)
  | ⟨0, _⟩ => γ | ⟨j + 1, _⟩ => appendRhombus ρ₁ ρ₂ ⟨j, by omega⟩

/-- Composing an orientable rhombus equivalence with an orientable cobordism to rhombi. -/
theorem IsOrientablyRhombusEquiv.trans_cobordantToRhombi {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) {k₁ k₂ : ℕ}
    {γ : IntegralCurve n₁} {η : IntegralCurve n₂} {ρ : Fin k₂ → UnitRhombus}
    (h₁ : IsOrientablyRhombusEquiv k₁ γ η) (h₂ : IsOrientablyCobordantToRhombi η k₂ ρ) :
    ∃ ρ' : Fin (k₁ + k₂) → UnitRhombus, IsOrientablyCobordantToRhombi γ (k₁ + k₂) ρ' := by
  rcases h₁ with ⟨ρ₁, h₁⟩
  let L₁ : Fin (k₁ + 1) → ℕ := fun i ↦ match i with | ⟨0, _⟩ => n₁ | ⟨_ + 1, _⟩ => 4
  let L₂ : Fin k₂ → ℕ := fun _ ↦ 4
  have hglued := glue_right_family (L₂ := L₂) (γ₂ := ρ) hn₂ (moveSecondToLast_dome h₁) h₂
  let eOut : Fin ((k₁ + 1) + k₂) ≃ Fin ((k₁ + k₂) + 1) := finCongr (by omega)
  have heOut_eq : ∀ (x : Fin ((k₁ + 1) + k₂)),
      (⟨x.1, by omega⟩ : Fin ((k₁ + k₂) + 1)) = eOut x := fun _ ↦ Fin.ext rfl
  refine ⟨Fin.append ρ₁ ρ, HasOrientableDome.of_equiv eOut (fun i ↦ ?_) (fun i j ↦ ?_) hglued⟩
  · rcases i with ⟨_ | m, hm⟩; · rfl
    · by_cases hlt : m + 1 < k₁ + 1
      · rw [unionLengths_left L₁ L₂ ⟨m + 1, hm⟩ hlt]; rfl
      · rw [unionLengths_right L₁ L₂ ⟨m + 1, hm⟩ hlt]; rfl
  · rcases i with ⟨_ | m, hm⟩
    · have h0 := unionLengths_left L₁ L₂ ⟨0, hm⟩ (Nat.zero_lt_succ k₁)
      rw [unionCurves_vertex_left _ _ ⟨0, hm⟩ (Nat.zero_lt_succ k₁)]
      exact curve_vertex_eq_of_idx_cast (cobordOutC γ ρ₁ ρ) (heOut_eq ⟨0, hm⟩) h0 h0 j
    · by_cases hlt : m + 1 < k₁ + 1
      · have hL := unionLengths_left L₁ L₂ ⟨m + 1, hm⟩ hlt
        rw [unionCurves_vertex_left _ _ ⟨m + 1, hm⟩ hlt]
        have hs := curve_vertex_eq_of_idx_cast (cobordOutC γ ρ₁ ρ) (heOut_eq ⟨m + 1, hm⟩) hL hL j
        dsimp only [cobordOutC, appendRhombus] at hs
        rwa [fin_append_castAdd ρ₁ ρ m (by omega) (by omega)] at hs
      · have hR := unionLengths_right L₁ L₂ ⟨m + 1, hm⟩ hlt
        rw [unionCurves_vertex_right _ _ ⟨m + 1, hm⟩ hlt]
        have hs := curve_vertex_eq_of_idx_cast (cobordOutC γ ρ₁ ρ) (heOut_eq ⟨m + 1, hm⟩) hR hR j
        dsimp only [cobordOutC, appendRhombus] at hs
        rw [fin_append_natAdd ρ₁ ρ m (by omega) (by omega),
          (Fin.ext (by dsimp; omega) : (⟨m - k₁, by omega⟩ : Fin k₂) =
            ⟨(⟨m + 1, hm⟩ : Fin ((k₁ + 1) + k₂)).1 - (k₁ + 1), by omega⟩)] at hs; exact hs

end Papers.arxiv_2408_02517
